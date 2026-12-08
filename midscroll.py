#!/usr/bin/python3
import argparse
import asyncio
import logging
import math
import os
import re
import socket
import struct
import sys
import time

from evdev import InputDevice, UInput, ecodes as e, list_devices

VERSION = "1.15"

log = logging.getLogger("midscroll")

# ---- Tuning (override in /etc/midscroll.conf or via CLI) ------------------
# Speed curve from Chromium/Edge's autoscroll:
#   velocity_px_per_sec = SPEED_MULT * |offset_px| ^ SPEED_EXP   (per axis)
# with a 15 px per-axis dead zone. Chromium uses 0.000008 * d^2.2 in px/ms;
# SPEED_MULT is that times 1000.
DEADZONE_PX = 15.0        # per-axis dead zone, as in Chromium
SPEED_MULT = 0.008        # px/sec multiplier, overall speed
SPEED_EXP = 2.2           # exponent: slow near the press point, fast far
MAX_PX_PER_SEC = 30000.0  # safety cap on scroll speed
PX_PER_NOTCH = 55.0       # how many px one wheel notch scrolls in your apps
MAX_DRAG_PX = 1200.0      # cap on effective drag distance (~screen height)
TICK_HZ = 90.0            # scroll event rate (higher = smoother)
NATURAL = False           # True inverts scroll direction
TOGGLE_MODE = False       # True: click to start/stop instead of hold-and-drag
CLICK_TO_LOCK = False     # True (with TOGGLE_MODE off): hold-and-drag scrolls
                          #   until release, a plain middle click locks
                          #   autoscroll on until the next click
SHOW_BADGE = True         # False: no badge at the anchor while scrolling
RELEASE_BLACKLISTED = True  # True: hand the mouse straight to a blacklisted
                            #   app (no relay, no added latency) while it
                            #   has focus
SCROLL_CURSOR = False     # True: the ghost is the theme's scroll cursor
                          #   (all-scroll / ns-resize / ew-resize), like
                          #   Chromium's own autoscroll, in hold and lock
DESKTOP_SCROLL = False    # True: also autoscroll over the desktop and panels
GHOST_CURSOR = True       # True: helper draws a cursor at the dragged point
GHOST_SCALE = 1.0         # ghost travel per unit of mouse motion
SNAP_CURSOR_ON_RELEASE = True   # True: warp the anchored cursor to the
                                # ghost position once the drag ends

# Window-class substrings (case-insensitive) over which midscroll pauses
# and the middle button behaves natively.
BLACKLIST = ["freecad", "orcaslicer", "minecraft"]

# Devices to grab even though they aren't detected as a mouse, and devices
# never to grab even if they are. Entries are device specs (see
# device_matches): a /dev/input path, "vendor:product" in hex, or a
# case-insensitive part of the device name.
EXTRA_DEVICES = []
IGNORE_DEVICES = []

# Grabbing a keyboard means this root daemon reads every key on it, and it
# loses key repeat and LEDs on the way through the mirror, so midscroll
# refuses keyboard-class devices even when a config asks for one. Only a
# root edit of the config file turns this on: midscroll-apply (the
# pkexec-reachable writer behind the settings GUI) refuses to set it.
ALLOW_KEYBOARDS = False

# Desktop-environment shells (desktop, panels, taskbars) - autoscroll over
# these is almost never wanted (on KDE it switches virtual desktops; panels
# have nothing to scroll). Blocked exactly like BLACKLIST, but only while
# DESKTOP_SCROLL is off (the default). Lowercase, to match parse_blacklist.
DESKTOP_SHELLS = ["plasmashell", "nemo-desktop", "xfdesktop", "waybar",
                  "xfce4-panel", "org.gnome.shell", "gjs"]

HIRES_PER_LINE = 120      # kernel convention: 120 hi-res units per notch
MAX_TICK_DT = 0.25        # cap the per-tick time step (see ticker())
GHOST_HZ = 60.0           # rate of ghost-cursor updates to the helper
RELEASE_FREEZE_SEC = 0.1  # absorb motion immediately after button release
PHYS_MARKER = "midscroll"  # phys string on our mirrors, so we skip our own
CONFIG_PATH = "/etc/midscroll.conf"
SOCK_DIR = "/run/midscroll"
SOCK_PATH = SOCK_DIR + "/state.sock"
DEV_DIR = "/dev/input"

# Bounds. The config picks which devices a root daemon opens and the state
# socket is reachable by every logged-in user, so both are kept small
# enough that a bad or hostile value costs nothing.
MAX_CONFIG_BYTES = 65536   # a config bigger than this is ignored
MAX_SPECS = 32             # device specs per list
MAX_SPEC_LEN = 128         # characters per device spec
MIN_NAME_SPEC = 3          # a shorter name fragment would match everything
MAX_GRABBED = 16           # devices grabbed at once
MAX_CLIENTS = 16           # state-socket connections
MAX_CLIENTS_PER_UID = 4
SOCK_LIMIT = 4096          # per-connection read buffer
MAX_FOCUS_LEN = 256        # characters kept from a focus report
WRITE_SKIP_BYTES = 4096    # skip updates for a client this far behind
WRITE_DROP_BYTES = 65536   # disconnect a client this far behind

FLOAT_KEYS = {"DEADZONE_PX", "TICK_HZ", "SPEED_MULT", "SPEED_EXP",
              "MAX_PX_PER_SEC", "PX_PER_NOTCH", "MAX_DRAG_PX", "GHOST_SCALE"}
BOOL_KEYS = {"NATURAL", "TOGGLE_MODE", "DESKTOP_SCROLL", "GHOST_CURSOR",
             "SNAP_CURSOR_ON_RELEASE", "ALLOW_KEYBOARDS", "CLICK_TO_LOCK",
             "SHOW_BADGE", "SCROLL_CURSOR", "RELEASE_BLACKLISTED"}
DEVICE_KEYS = {"EXTRA_DEVICES", "IGNORE_DEVICES"}
# Zero would divide by zero (TICK_HZ, PX_PER_NOTCH) or make the daemon
# silently never scroll; only the dead zone may be zero.
POSITIVE_KEYS = FLOAT_KEYS - {"DEADZONE_PX"}

# A device spec written as vendor:product, both hex.
VID_PID_RE = re.compile(r"^[0-9a-fA-F]{1,4}:[0-9a-fA-F]{1,4}$")
# Keys a device must have for us to call it a keyboard.
KEYBOARD_KEYS = (e.KEY_A, e.KEY_Z, e.KEY_SPACE, e.KEY_ENTER)


def parse_bool(text):
    value = text.strip().lower()
    if value in ("1", "true", "yes", "on"):
        return True
    if value in ("0", "false", "no", "off"):
        return False
    raise ValueError(f"invalid boolean {text!r}")


def validate(key, val):
    """Return an error string if val is out of bounds for key, else None."""
    if not math.isfinite(val):
        return "must be a finite number"
    if key in POSITIVE_KEYS and val <= 0:
        return "must be strictly greater than zero"
    if val < 0:
        return "must not be negative"
    return None


def parse_blacklist(text):
    return [p.strip().lower() for p in text.split(",") if p.strip()]


def spec_kind(spec):
    """Which of the three device-spec forms this is."""
    if spec.startswith("/"):
        return "path"
    if VID_PID_RE.match(spec):
        return "id"
    return "name"


def parse_devices(text):
    """Device specs from a comma-separated config value."""
    return validate_devices(text.split(","))


def validate_devices(parts):
    """The usable device specs out of parts, bounds enforced.

    Rejects what would be dangerous rather than merely wrong: a path
    outside /dev/input (nothing else can be an input node), and a name
    fragment so short it would match half the devices on the machine and
    have us exclusively grab them all.
    """
    specs = []
    for part in parts:
        spec = part.strip()
        if not spec:
            continue
        if len(specs) >= MAX_SPECS:
            log.error("config: more than %d device specs; ignoring the rest",
                      MAX_SPECS)
            break
        if len(spec) > MAX_SPEC_LEN:
            log.error("config: device spec longer than %d characters "
                      "ignored: %.40s...", MAX_SPEC_LEN, spec)
            continue
        kind = spec_kind(spec)
        if kind == "path" and not spec.startswith(DEV_DIR + "/"):
            log.error("config: device path %r ignored: must be under %s",
                      spec, DEV_DIR)
            continue
        if kind == "name" and len(spec) < MIN_NAME_SPEC:
            log.error("config: device name %r ignored: at least %d "
                      "characters, so it can't match everything",
                      spec, MIN_NAME_SPEC)
            continue
        specs.append(spec)
    return specs


def read_config_text(path):
    """The config file's text, or None if it is missing or untrustworthy.

    This file decides which devices the daemon opens and grabs, so it is
    only honoured when root owns it and nobody else can write it. The
    check is done with fstat on the open descriptor (and O_NOFOLLOW on the
    way in), so there is no window between checking and reading.
    """
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    except FileNotFoundError:
        return None
    except OSError as err:
        log.error("config: cannot read %s: %s", path, err)
        return None
    with os.fdopen(fd, "rb") as f:
        st = os.fstat(f.fileno())
        if st.st_uid != 0 or st.st_mode & 0o022:
            log.error("config: ignoring %s: it must be owned by root and not "
                      "writable by group or others (uid %d, mode %04o)",
                      path, st.st_uid, st.st_mode & 0o7777)
            return None
        data = f.read(MAX_CONFIG_BYTES + 1)
    if len(data) > MAX_CONFIG_BYTES:
        log.error("config: ignoring %s: larger than %d bytes",
                  path, MAX_CONFIG_BYTES)
        return None
    return data.decode("utf-8", "replace")


def load_config(path=CONFIG_PATH):
    text = read_config_text(path)
    if text is None:
        return
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if "=" not in line:
            continue
        k, v = (p.strip() for p in line.split("=", 1))
        if k in FLOAT_KEYS:
            try:
                val = float(v)
            except ValueError:
                log.error("config: bad value for %s: %r (keeping %g)",
                          k, v, globals()[k])
                continue
            err = validate(k, val)
            if err:
                log.error("config: %s = %g rejected: %s (keeping %g)",
                          k, val, err, globals()[k])
                continue
            globals()[k] = val
        elif k in BOOL_KEYS:
            try:
                globals()[k] = parse_bool(v)
            except ValueError as err:
                log.error("config: %s = %r rejected: %s (keeping %s)",
                          k, v, err, globals()[k])
        elif k == "BLACKLIST":
            globals()["BLACKLIST"] = parse_blacklist(v)
        elif k in DEVICE_KEYS:
            globals()[k] = parse_devices(v)
        else:
            log.warning("config: unknown key %s", k)


def _peer_uid(sock):
    """UID of the process on the other end of a unix socket, or None."""
    if sock is None:
        return None
    try:
        creds = sock.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED,
                                struct.calcsize("3i"))
        _pid, uid, _gid = struct.unpack("3i", creds)
        return uid
    except OSError:
        return None


def _peer_pid(sock):
    if sock is None:
        return None
    try:
        creds = sock.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED,
                                struct.calcsize("3i"))
        pid, _uid, _gid = struct.unpack("3i", creds)
        return pid
    except OSError:
        return None


def _peer_is_overlay(pid):
    """Sanity check that a socket peer is the overlay helper.

    The overlay is a Python script, so /proc/<pid>/cmdline reads
    "/usr/bin/python3 /usr/bin/midscroll-overlay": through its shebang, and
    again after it re-execs itself to set LD_PRELOAD. argv[0] is therefore
    the interpreter, and the script name is the first non-option argument.
    The seat check on the peer's uid is the real gate; this only keeps
    unrelated processes of a logged-in user from being counted as helpers.
    """
    if pid is None:
        return False
    names = ("midscroll-overlay", "midscroll-overlay.py")
    try:
        with open(f"/proc/{pid}/cmdline", "rb") as f:
            argv = [a.decode("utf-8") for a in f.read().split(b"\0") if a]
    except (OSError, UnicodeDecodeError):
        return False
    if not argv:
        return False
    first = os.path.basename(argv[0])
    if first in names:
        return True
    if first.startswith("python"):
        for arg in argv[1:]:
            if arg.startswith("-"):
                continue
            return os.path.basename(arg) in names
    return False


def _uid_state(uid):
    """logind's STATE for a uid ("active", "online", ...), or "".

    logind writes /run/systemd/users/<uid> with a STATE line for each
    logged-in user. Without logind every uid comes back as "" and is
    trusted with nothing.
    """
    try:
        with open(f"/run/systemd/users/{uid}") as f:
            for line in f:
                if line.startswith("STATE="):
                    return line.strip()[len("STATE="):]
    except OSError:
        pass
    return ""


def _uid_has_seat(uid):
    """True if uid is a user logged in on a seat (not a service account).

    We only trust focus reports from such a user, so a random local
    process (sandboxed app, service account) can't feed the daemon and
    pause it.
    """
    return _uid_state(uid) in ("active", "online")


def _uid_is_active(uid):
    """True if uid owns the session currently in front of the screen.

    Stricter than _uid_has_seat: cursor motion goes only to the session
    that is actually being used, never to another user's backgrounded one.
    """
    return _uid_state(uid) == "active"


class FocusClient:
    def __init__(self, uid):
        self.uid = uid


class FocusFilter:
    """The focused window class reported by each connected helper.

    The root daemon can't see session windows itself, so every
    midscroll-overlay reports its focused window's class. We keep one
    entry per helper and pause midscroll when any of them has a
    blacklisted app focused. Keeping them separate means one helper
    disconnecting can't wipe another's report.
    """

    def __init__(self):
        self.by_client = {}

    def update(self, client, wclass):
        if not _uid_is_active(client.uid):
            return
        # Bounded and stripped of control characters: this string comes
        # off a socket and ends up in the journal.
        clean = "".join(c for c in wclass if c.isprintable())[:MAX_FOCUS_LEN]
        self.by_client[client] = clean
        log.debug("focus: %r (blocked=%s)", clean, self.blocked)

    def remove(self, client):
        self.by_client.pop(client, None)

    @property
    def releases(self):
        """Whether a blacklisted app (not a desktop shell) has focus."""
        for client, wclass in self.by_client.items():
            if not _uid_is_active(client.uid):
                continue
            c = wclass.lower()
            if any(b in c for b in BLACKLIST):
                return True
        return False

    @property
    def blocked(self):
        blockers = BLACKLIST if DESKTOP_SCROLL else BLACKLIST + DESKTOP_SHELLS
        for client, wclass in self.by_client.items():
            if not _uid_is_active(client.uid):
                continue
            c = wclass.lower()
            if any(b in c for b in blockers):
                return True
        return False


class Notifier:
    """State socket shared with session helpers (midscroll-overlay).

    Sends b"1\\n" when a drag-scroll starts and b"0\\n" when it stops (and
    the current state on connect) so the helper can draw the badge, plus
    "pos <dx> <dy>" lines while an anchored drag is running so it can draw
    the ghost cursor; reads "focus <window class>" lines back to drive the
    blacklist.

    Security notes, because this socket is reachable by every logged-in
    user: only helpers running as a user logged in on a seat are accepted
    (_uid_has_seat), the number of connections is capped overall and per
    uid, lines in are length-bounded, and the "pos" stream - the only
    thing here that says anything about what the user is doing - goes only
    to the session that is currently active. Positions are offsets from
    the anchor, never absolute coordinates. Purely advisory otherwise:
    scrolling works with no listeners, and failing to bind is non-fatal.
    """

    def __init__(self, focus):
        self.focus = focus
        self.writers = {}       # writer -> peer uid
        self.msg = b"0\n"
        self.server = None
        self.last_pos = None
        self.active_uids = frozenset()
        self.ghost_visible = None

    async def start(self):
        try:
            os.makedirs(SOCK_DIR, exist_ok=True)
            try:
                os.unlink(SOCK_PATH)
            except FileNotFoundError:
                pass
            # limit= bounds what one peer can make us buffer per line.
            self.server = await asyncio.start_unix_server(
                self._client, SOCK_PATH, limit=SOCK_LIMIT)
            # World-accessible so any session's helper can connect; each
            # connection is then checked by peer UID before we trust it.
            # The directory above is root-only (RuntimeDirectory=), so
            # nobody else can create or replace this socket.
            os.chmod(SOCK_PATH, 0o666)
        except OSError as err:
            log.warning("overlay socket unavailable: %s", err)

    def _too_many(self, uid):
        if len(self.writers) >= MAX_CLIENTS:
            return True
        same = sum(1 for u in self.writers.values() if u == uid)
        return same >= MAX_CLIENTS_PER_UID

    async def _client(self, reader, writer):
        peer_socket = writer.get_extra_info("socket")
        uid = _peer_uid(peer_socket)
        pid = _peer_pid(peer_socket)
        if (uid is None or not _uid_has_seat(uid)
                or not _peer_is_overlay(pid)):
            log.debug("rejected state socket peer uid=%s pid=%s", uid, pid)
            writer.close()
            return
        if self._too_many(uid):
            # Every connection costs a broadcast slot at GHOST_HZ, so a
            # user can't open thousands and make us spin.
            log.warning("too many state-socket clients; refusing uid %s", uid)
            writer.close()
            return
        client = FocusClient(uid)
        self.writers[writer] = uid
        self.active_uids = frozenset(
            u for u in set(self.writers.values()) if _uid_is_active(u))
        try:
            writer.write(self.msg)
            while True:
                line = await reader.readline()
                if not line:
                    break
                text = line.decode("utf-8", "replace").strip()
                if text.startswith("focus "):
                    self.focus.update(client, text[len("focus "):])
                elif (text.startswith("accel ")
                      and _uid_is_active(client.uid)):
                    _set_pointer_accel(text[len("accel "):])
                elif (text.startswith("bounds ")
                      and _uid_is_active(client.uid)):
                    _set_screen_bounds(text[len("bounds "):])
        except (OSError, ConnectionError, ValueError):
            pass  # ValueError: line over SOCK_LIMIT, drop the peer
        finally:
            self.writers.pop(writer, None)
            self.focus.remove(client)
            writer.close()

    def _drop(self, writer):
        self.writers.pop(writer, None)
        try:
            writer.close()
        except (OSError, ConnectionError):
            pass

    def _broadcast(self, msg, active_only=False):
        for w, uid in list(self.writers.items()):
            if active_only and uid not in self.active_uids:
                continue
            try:
                # A helper that stops reading must not grow our memory:
                # skip it while it is behind, drop it if it stays behind.
                pending = w.transport.get_write_buffer_size()
                if pending > WRITE_DROP_BYTES:
                    log.warning("dropping a state-socket client that is "
                                "not reading (uid %s)", uid)
                    self._drop(w)
                    continue
                if pending > WRITE_SKIP_BYTES:
                    continue
                w.write(msg)
            except (OSError, ConnectionError, AttributeError):
                self._drop(w)

    def set(self, active):
        msg = b"1\n" if active else b"0\n"
        if msg == self.msg:
            return
        self.msg = msg
        self.last_pos = None  # each drag re-sends its position
        self.last_shape = None
        global SCREEN_BOUNDS
        SCREEN_BOUNDS = None  # the next anchor's screen is reported anew
        if active:
            # Re-checked per drag: sessions switch while we run.
            self.active_uids = frozenset(
                u for u in set(self.writers.values()) if _uid_is_active(u))
            # Before "1", so the badge is decided before anything shows.
            self._broadcast(b"badge %d\n" % int(SHOW_BADGE))
        self._broadcast(msg)

    def heartbeat(self):
        """Re-send "1" during a drag so the helper's watchdog stays quiet.

        set() and pos() only speak on change, so a drag held still for a few
        seconds would otherwise look like a dead daemon and be hidden.
        """
        if self.msg == b"1\n":
            self._broadcast(self.msg)

    def pos(self, dx, dy):
        """Offset of the ghost cursor from the anchor, in screen pixels."""
        if self.msg != b"1\n":
            return
        p = (int(dx), int(dy))
        if p == self.last_pos:
            return
        self.last_pos = p
        self._broadcast(b"pos %d %d\n" % p, active_only=True)

    def shape(self, name):
        """Which scroll cursor the ghost shows: all, ns or ew."""
        if self.msg != b"1\n" or name == getattr(self, "last_shape", None):
            return
        self.last_shape = name
        self._broadcast(b"shape %s\n" % name.encode(), active_only=True)

    def ghost(self, visible):
        if visible == self.ghost_visible:
            return
        self.ghost_visible = visible
        self._broadcast(b"ghost %d\n" % int(visible), active_only=True)


class State:
    """Scroll session for one grabbed mouse.

    ``ui`` is that mouse's own uinput mirror: scroll events for this session
    are injected through it, and it carries the source mouse's identity so
    the compositor keeps the mouse's per-device pointer settings.
    """

    def __init__(self, ui):
        self.ui = ui
        self.reset()

    def reset(self):
        self.pending = False      # middle held, deadzone not yet exceeded
        self.active = False       # hold-drag scrolling
        self.toggled = False      # toggle-mode scrolling (no button held)
        self.passthrough = False  # middle held over a blacklisted app
        self.eat_release = None   # button whose release to swallow (toggle)
        self.release_pending = False
        self.release_frozen_until = 0.0
        self.dx = 0.0             # cursor offset from the origin
        self.dy = 0.0
        self.acc_v = 0.0          # fractional hi-res units carried over
        self.acc_h = 0.0
        self.notch_v = 0.0        # hi-res units accumulated toward a notch
        self.notch_h = 0.0
        self.axis = None          # "ns" or "ew" once a scroll picks one

    @property
    def scrolling(self):
        """True whenever scroll events should be emitted this tick."""
        return self.active or self.toggled

    def press(self):
        self.reset()
        self.pending = True

    def begin_toggle(self):
        """Start toggle-mode autoscroll, anchored at the current point."""
        self.reset()
        self.toggled = True

    def release(self):
        """Return (was_click, dx, dy).

        dx/dy are the accumulated drag offset at release time, before it's
        cleared.  A plain middle-click (no drag) returns dx=0, dy=0.
        """
        was_click = self.pending
        dx, dy = self.dx, self.dy
        self.reset()
        return was_click, dx, dy


def _clamp(v):
    # The cursor is anchored during a drag, so nothing bounds the drag
    # distance on its own; cap it the way Windows caps the cursor at the
    # screen edge, so slowing down never needs a huge reverse drag.
    return math.copysign(min(abs(v), MAX_DRAG_PX), v)


WARP_NAME = "midscroll-warp"
_warp = None


def _warp_device():
    """A pointer used only to put the cursor where the ghost was.

    The mirror carries the mouse's own acceleration, which turns one big
    snap into a jump far past the ghost. This device moves 1:1: KDE keeps
    its flat, speed 0 profile under this name (midscroll-overlay sets it),
    so a snap lands on the ghost's pixel. Without BTN_MIDDLE it is never
    grabbed as a mouse.
    """
    global _warp
    if _warp is None:
        try:
            _warp = UInput({e.EV_KEY: [e.BTN_LEFT],
                            e.EV_REL: [e.REL_X, e.REL_Y]},
                           name=WARP_NAME, vendor=1, product=1,
                           phys=PHYS_MARKER)
        except OSError as err:
            log.warning("cannot open the warp pointer: %s", err)
            return None
    return _warp


def _snap_cursor(ui, dx, dy):
    """Move the pointer by the ghost's offset, through the 1:1 warp device.

    Falls back to the mirror, one axis per report so acceleration doesn't
    couple them, when the warp device can't be opened.
    """
    x, y = int(dx), int(dy)
    warp = _warp_device()
    if warp is not None:
        if x:
            warp.write(e.EV_REL, e.REL_X, x)
        if y:
            warp.write(e.EV_REL, e.REL_Y, y)
        warp.syn()
        return
    if x:
        ui.write(e.EV_REL, e.REL_X, x)
        ui.syn()
    if y:
        ui.write(e.EV_REL, e.REL_Y, y)
        ui.syn()


def _finish_release(st, ui, notifier):
    """Finish a middle release after its evdev report is complete."""
    was_click, dx, dy = st.release()
    # A drag released before the ticker promoted it is still a drag.
    was_click = (was_click and abs(dx) <= DEADZONE_PX
                 and abs(dy) <= DEADZONE_PX)
    if SNAP_CURSOR_ON_RELEASE:
        sx = int(dx * GHOST_SCALE)
        sy = int(dy * GHOST_SCALE)
        if sx or sy:
            log.info("snap cursor: dx=%g dy=%g", sx, sy)
            _snap_cursor(ui, sx, sy)
    notifier.ghost(False)
    st.release_frozen_until = time.monotonic() + RELEASE_FREEZE_SEC
    return was_click


def _anchors_toggle():
    """Whether a locked scroll pins the pointer and shows the ghost too."""
    return GHOST_CURSOR and SCROLL_CURSOR


# Each mouse's KDE acceleration, by device name, as midscroll-overlay
# reports it: name -> (adaptive, speed). The daemon can't read the user's
# config itself, and the mirror carries the mouse's name, so KWin applies
# the same settings to it.
POINTER_ACCEL = {}
MAX_ACCEL_NAMES = 32
# The screen around this scroll's anchor, as offsets (min x, max x, min y,
# max y) the overlay reports once it knows the anchor. The ghost and the
# snap stop at the screen edge, as the real cursor would. None until then.
SCREEN_BOUNDS = None
MAX_BOUND_PX = 100000


def _set_screen_bounds(text):
    """Parse a "bounds <min x> <max x> <min y> <max y>" line."""
    global SCREEN_BOUNDS
    try:
        x0, x1, y0, y1 = (int(v) for v in text.split())
    except ValueError:
        return
    if (all(abs(v) <= MAX_BOUND_PX for v in (x0, x1, y0, y1))
            and x0 <= 0 <= x1 and y0 <= 0 <= y1):
        SCREEN_BOUNDS = (x0, x1, y0, y1)


def _in_bounds(v, lo, hi):
    """Clamp a ghost offset (in drag units) to screen offsets lo..hi."""
    scale = GHOST_SCALE or 1.0
    return min(max(v, lo / scale), hi / scale)


def _set_pointer_accel(text):
    """Parse an "accel <adaptive 0|1> <speed> <name>" line from a helper."""
    parts = text.split(" ", 2)
    if len(parts) != 3 or parts[0] not in ("0", "1"):
        return
    try:
        speed = max(-1.0, min(1.0, float(parts[1])))
    except ValueError:
        return
    if not math.isfinite(speed):
        return
    name = "".join(c for c in parts[2] if c.isprintable())[:MAX_FOCUS_LEN]
    if name not in POINTER_ACCEL and len(POINTER_ACCEL) >= MAX_ACCEL_NAMES:
        return
    POINTER_ACCEL[name] = (parts[0] == "1", speed)


def _udev_dpi(dev):
    """The mouse's MOUSE_DPI from hwdb, as libinput reads it, else 1000."""
    try:
        minor = os.minor(os.stat(dev.path).st_rdev)
        with open(f"/run/udev/data/c13:{minor}") as f:
            for line in f:
                if line.startswith("E:MOUSE_DPI="):
                    entries = line.strip().split("=", 1)[1].split()
                    pick = next((x for x in entries if x.startswith("*")),
                                entries[0] if entries else "")
                    return max(1, int(pick.lstrip("*").split("@")[0]))
    except (OSError, ValueError, IndexError, AttributeError):
        pass
    return 1000


class PointerAccel:
    """libinput 1.32's pointer acceleration, so the ghost moves like the cursor.

    A port of filter-mouse.c (the adaptive profile) and the two-tracker
    velocity in filter.c, which is what a mouse without velocity averaging
    gets; the flat profile is a constant factor. Fed every motion frame of
    one mouse, scrolling or not, so its velocity history matches libinput's.
    """

    MOTION_TIMEOUT_US = 1_000_000

    def __init__(self, dev):
        self.name = dev.name
        self.dpi = _udev_dpi(dev)
        self.last_time = None   # us of the previous motion frame
        self.last_velocity = 0.0

    def _profile(self, speed_in, speed):
        """pointer_accel_profile_linear, velocities in units/us."""
        threshold = max(0.0004 - 0.00025 * speed, 0.0002)
        max_accel = 2.0 + 1.5 * speed
        incline = 1.1 + 0.75 * speed
        ms = speed_in * 1000.0
        if ms < 0.07:
            factor = 10 * ms + 0.3
        elif speed_in < threshold:
            factor = 1.0
        else:
            factor = incline * (speed_in - threshold) * 1000.0 + 1
        return min(max_accel, factor)

    def apply(self, dx, dy, t_us):
        """Accelerated (dx, dy) in screen pixels for one motion frame."""
        adaptive, speed = POINTER_ACCEL.get(self.name, (False, 0.0))
        nx = dx * 1000.0 / self.dpi
        ny = dy * 1000.0 / self.dpi
        last, self.last_time = self.last_time, t_us
        if not adaptive:
            return nx * (1.0 + speed), ny * (1.0 + speed)
        if last is None or t_us - last > self.MOTION_TIMEOUT_US:
            tdelta = self.MOTION_TIMEOUT_US + 1
        else:
            tdelta = max(t_us - last, 0) + 1
        velocity = math.hypot(nx, ny) / tdelta
        factor = (self._profile(velocity, speed)
                  + self._profile(self.last_velocity, speed)
                  + 4.0 * self._profile((self.last_velocity + velocity) / 2,
                                        speed)) / 6.0
        self.last_velocity = velocity
        return nx * factor, ny * factor


# Keyboards whose modifier state a middle press checks, refreshed now and
# then.
# Each check opens the node, asks the kernel which keys are down right now
# (EVIOCGKEY, one snapshot) and closes it: no key events are ever read.
_KEYBOARDS = {"paths": [], "at": -1e9}
KEYBOARD_RESCAN_SEC = 10.0
_KEY_BYTES = e.KEY_MAX // 8 + 1
_EVIOCGKEY = (2 << 30) | (_KEY_BYTES << 16) | (ord("E") << 8) | 0x18
# Any of these held makes a middle press a normal click: only a bare
# middle click autoscrolls.
MODIFIER_KEYS = (e.KEY_LEFTSHIFT, e.KEY_RIGHTSHIFT, e.KEY_LEFTCTRL,
                 e.KEY_RIGHTCTRL, e.KEY_LEFTALT, e.KEY_RIGHTALT,
                 e.KEY_LEFTMETA, e.KEY_RIGHTMETA)


def _keyboard_paths():
    now = time.monotonic()
    if now - _KEYBOARDS["at"] < KEYBOARD_RESCAN_SEC:
        return _KEYBOARDS["paths"]
    found = []
    for path in list_devices():
        try:
            dev = InputDevice(path)
        except OSError:
            continue
        try:
            if (PHYS_MARKER not in (dev.phys or "")
                    and any(k in dev.capabilities().get(e.EV_KEY, ())
                            for k in MODIFIER_KEYS)):
                found.append(path)
        except OSError:
            pass
        finally:
            dev.close()
    _KEYBOARDS.update(paths=found, at=now)
    return found


def _modifier_held():
    """Whether Shift, Ctrl, Alt or Meta is down on any keyboard right now."""
    import fcntl
    buf = bytearray(_KEY_BYTES)
    for path in _keyboard_paths():
        try:
            fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC)
        except OSError:
            _KEYBOARDS["at"] = -1e9  # a keyboard went away; rescan next time
            continue
        try:
            fcntl.ioctl(fd, _EVIOCGKEY, buf)
        except OSError:
            continue
        finally:
            os.close(fd)
        if any(buf[k // 8] & (1 << (k % 8)) for k in MODIFIER_KEYS):
            return True
    return False


def _lock_axis(st):
    """Pick the axis the first time the offset leaves the dead zone.

    The scroll then stays on it (up/down or left/right) until it ends,
    however the hand drifts.
    """
    if st.axis is None and (abs(st.dx) > DEADZONE_PX
                            or abs(st.dy) > DEADZONE_PX):
        st.axis = "ns" if abs(st.dy) >= abs(st.dx) else "ew"
    return st.axis


def _shape(st):
    """The scroll cursor: 4-way until an axis is picked, then that axis."""
    return _lock_axis(st) or "all"


def _is_button(code):
    """True for a mouse button code (BTN_LEFT/RIGHT/MIDDLE/SIDE/...)."""
    return e.BTN_MOUSE <= code < e.BTN_JOYSTICK



def speed_px(offset):
    """Pixels/second for a per-axis offset from the press point.

    Inside the dead zone the speed is zero; outside it grows as
    offset^2.2, so small drags crawl and full-screen drags fly.
    """
    if abs(offset) <= DEADZONE_PX:
        return 0.0
    v = SPEED_MULT * abs(offset) ** SPEED_EXP
    return math.copysign(min(v, MAX_PX_PER_SEC), offset)


async def ticker(states, notifier, focus):
    # Measure the real time between ticks instead of assuming 1/TICK_HZ:
    # under load asyncio.sleep overshoots, and using the nominal step
    # would quietly make scrolling slower than configured.
    last = time.monotonic()
    last_ghost = last
    last_beat = last
    while True:
        await asyncio.sleep(1.0 / TICK_HZ)
        now = time.monotonic()
        dt = min(now - last, MAX_TICK_DT)  # cap so a stall can't lurch
        last = now
        for st in list(states.values()):
            try:
                tick(st, dt, focus)
            except Exception as err:  # one bad tick must not kill the loop
                log.error("tick error: %r", err)
        notifier.set(any(st.scrolling for st in states.values()))
        if now - last_beat >= 1.0:
            last_beat = now
            notifier.heartbeat()
        if GHOST_CURSOR and now - last_ghost >= 1.0 / GHOST_HZ:
            last_ghost = now
            # Only an anchored drag has a ghost: in toggle mode the real
            # cursor moves, so there is nothing to stand in for it.
            dragging = [s for s in states.values()
                        if s.active or (s.toggled and _anchors_toggle())]
            # One overlay cannot faithfully represent two independent
            # anchored pointers, so hide the ghost rather than showing the
            # wrong device's position.
            if len(dragging) == 1:
                dragging = dragging[0]
                if SCROLL_CURSOR:
                    notifier.shape(_shape(dragging))
                notifier.ghost(True)
                notifier.pos(dragging.dx * GHOST_SCALE,
                             dragging.dy * GHOST_SCALE)
            elif len(dragging) > 1:
                notifier.ghost(False)


def tick(st, dt, focus):
    if focus.blocked:
        # A blacklisted app is focused. Never scroll, and stop anything
        # already running (focus changed mid-scroll) so it can't keep
        # scrolling under the blacklisted app.
        if st.scrolling or st.pending:
            st.reset()
        return
    if (not TOGGLE_MODE and st.pending
            and (abs(st.dx) > DEADZONE_PX or abs(st.dy) > DEADZONE_PX)):
        st.pending = False
        st.active = True
        log.debug("scroll started")
    if not st.scrolling:
        return
    ui = st.ui
    s = 1 if NATURAL else -1
    to_hires = HIRES_PER_LINE / PX_PER_NOTCH
    # Drag down => wheel-down (negative REL_WHEEL); drag right => positive
    # REL_HWHEEL. Both axes at once allows diagonal panning.
    axis = _lock_axis(st)
    if axis != "ew":
        st.acc_v += s * speed_px(st.dy) * to_hires * dt
    if axis != "ns":
        st.acc_h += -s * speed_px(st.dx) * to_hires * dt
    wrote = False
    iv = int(st.acc_v)
    if iv:
        st.acc_v -= iv
        st.notch_v += iv
        ui.write(e.EV_REL, e.REL_WHEEL_HI_RES, iv)
        n = int(st.notch_v / HIRES_PER_LINE)
        if n:
            st.notch_v -= n * HIRES_PER_LINE
            ui.write(e.EV_REL, e.REL_WHEEL, n)
        wrote = True
    ih = int(st.acc_h)
    if ih:
        st.acc_h -= ih
        st.notch_h += ih
        ui.write(e.EV_REL, e.REL_HWHEEL_HI_RES, ih)
        n = int(st.notch_h / HIRES_PER_LINE)
        if n:
            st.notch_h -= n * HIRES_PER_LINE
            ui.write(e.EV_REL, e.REL_HWHEEL, n)
        wrote = True
    if wrote:
        ui.syn()


def _resync(ui, dev, held, st):
    """Release any virtual button the real device no longer holds down.

    Called after SYN_DROPPED, where the kernel dropped events on us and a
    button release may be among them. We compare the buttons we're holding
    on the virtual device against the real device's current state and let
    go of the difference, so a dropped release can't leave a stuck button.
    """
    active = dev.active_keys()
    changed = False
    for code in list(held):
        if code not in active:
            ui.write(e.EV_KEY, code, 0)
            held.discard(code)
            changed = True
    if e.BTN_MIDDLE not in active:
        if st.passthrough:
            st.passthrough = False
            ui.write(e.EV_KEY, e.BTN_MIDDLE, 0)  # we did press it through
            changed = True
        elif st.pending or st.active:
            st.release()  # drag button never went to the virtual device
                          # (dx/dy discarded; no snap needed on unplugged)
    if changed:
        ui.syn()


def make_uinput(dev):
    """A uinput mirror that carries the source mouse's identity.

    We grab the physical mouse and re-emit its events through this virtual
    device, so the compositor sees the mirror - not the real mouse - as the
    pointer. Copying the source's name and vendor/product/version lets
    libinput and KDE match the user's existing per-device settings (pointer
    speed, acceleration profile) to the mirror, rather than treating it as a
    brand-new device and falling back to defaults. A distinctive phys string
    lets us recognise and skip our own mirrors during hotplug.
    """
    caps = dev.capabilities(absinfo=False)
    keys = set(caps.get(e.EV_KEY, ()))
    keys |= set(range(e.BTN_MOUSE, e.BTN_JOYSTICK))  # all mouse button codes
    rels = set(caps.get(e.EV_REL, ()))
    rels |= {e.REL_X, e.REL_Y, e.REL_WHEEL, e.REL_HWHEEL,
             e.REL_WHEEL_HI_RES, e.REL_HWHEEL_HI_RES}  # codes we inject
    info = dev.info
    return UInput(
        {e.EV_KEY: sorted(keys), e.EV_REL: sorted(rels)},
        name=dev.name,
        vendor=info.vendor,
        product=info.product,
        version=info.version,
        bustype=info.bustype,
        phys=PHYS_MARKER,
    )


def phys_roundtrips():
    """True if a uinput device reports back the phys string we set on it.

    is_mouse() skips our own mirrors by their PHYS_MARKER, with the tracked
    device paths (our_paths) as backup. On a kernel where the phys string
    doesn't survive, is_mouse can't tell a mirror apart, so the operator
    should know the path tracking is doing all the work.
    """
    try:
        probe = UInput({e.EV_REL: [e.REL_X, e.REL_Y]},
                       name="midscroll self-check", phys=PHYS_MARKER)
    except OSError as err:
        log.warning("phys self-check: cannot open uinput: %s", err)
        return False
    try:
        dev = probe.device
        phys = (getattr(dev, "phys", "") or "") if dev else ""
        return PHYS_MARKER in phys
    finally:
        probe.close()


def _toggle_key(ev, st, ui, focus, notifier=None):
    """Handle a mouse-button event in toggle mode.

    Windows-Explorer style: a middle click starts autoscroll, then any
    click stops it. Returns True if the event was consumed (swallowed),
    False if it should be forwarded like a normal button press.
    """
    code = ev.code
    # Finish swallowing the click that stopped autoscroll: eat its release
    # so the app underneath never sees the stopping click.
    if ev.value == 0 and st.eat_release == code:
        st.eat_release = None
        return True
    if st.toggled:
        # Autoscroll is running: any button press stops it, consumed so the
        # click doesn't also land in whatever is under the cursor.
        if ev.value == 1:
            log.debug("toggle scroll stopped")
            dx, dy = st.dx, st.dy
            st.reset()
            st.eat_release = code
            if _anchors_toggle():
                if SNAP_CURSOR_ON_RELEASE:
                    _snap_cursor(ui, int(dx * GHOST_SCALE),
                                 int(dy * GHOST_SCALE))
                if notifier is not None:
                    notifier.ghost(False)
        return True
    # Idle: only the middle button starts autoscroll.
    if code == e.BTN_MIDDLE:
        if ev.value == 1:
            if focus.blocked or _modifier_held():
                st.passthrough = True
                ui.write(e.EV_KEY, e.BTN_MIDDLE, 1)
                ui.syn()
            else:
                st.pending = True
        elif ev.value == 0:
            if st.passthrough:
                st.passthrough = False
                ui.write(e.EV_KEY, e.BTN_MIDDLE, 0)
                ui.syn()
            elif st.pending:
                st.pending = False
                st.begin_toggle()
                log.debug("toggle scroll started")
        return True
    return False  # other buttons while idle pass straight through


RELEASE_POLL_SEC = 0.25


def _idle(st, held):
    """No button down and no scroll running: safe to hand the mouse over."""
    return not (held or st.pending or st.active or st.toggled
                or st.passthrough or st.release_pending
                or st.eat_release is not None)


async def _hand_over(dev, st, focus, accel, frame):
    """Let a blacklisted app have the mouse itself until it loses focus.

    Ungrabbing sends the mouse's events straight to the compositor, so a
    game gets them without this daemon relaying them. Nothing is read
    meanwhile. The mouse is grabbed back only with no button down on it,
    so neither side is left holding a press the other never released.
    """
    try:
        dev.ungrab()
    except OSError as err:
        log.warning("cannot release %s: %s", dev.name, err)
        return
    log.info("released %s while a blacklisted app has focus", dev.name)
    while True:
        while focus.releases:
            await asyncio.sleep(RELEASE_POLL_SEC)
        try:
            if dev.active_keys():
                await asyncio.sleep(0.02)
                continue
            # Drop what queued up while the compositor had the mouse.
            while dev.read_one() is not None:
                pass
            dev.grab()
            if dev.active_keys():
                # A button went down between the check and the grab: the
                # compositor saw its press, so let it see the release too.
                dev.ungrab()
                await asyncio.sleep(0.02)
                continue
        except OSError:
            return  # unplugged; the read loop ends on its next read
        break
    st.reset()
    frame[:] = [0, 0, False]
    accel.last_time = None
    log.info("grabbed %s again", dev.name)


async def pump(path, dev, states, tasks, focus, our_paths, notifier):
    """Grab one mouse and forward its events, intercepting middle-drags."""
    # Belt to is_mouse's phys check and main's our_paths skip: never pump one
    # of our own mirrors. Guards the brief hotplug window between a mirror
    # appearing and our_paths learning its path, so a phys hiccup can't drop
    # a root process into a 90 Hz input feedback loop.
    if PHYS_MARKER in (dev.phys or "") or path in our_paths:
        log.warning("refusing to grab our own mirror %s (%s)", dev.name, path)
        dev.close()
        tasks.pop(path, None)
        return
    try:
        dev.grab()
    except OSError as err:
        log.warning("cannot grab %s: %s", path, err)
        dev.close()
        tasks.pop(path, None)
        return
    try:
        ui = make_uinput(dev)
    except OSError as err:
        log.warning("cannot mirror %s: %s", dev.name, err)
        dev.close()
        tasks.pop(path, None)
        return
    mirror_path = ui.device.path if ui.device else None
    if mirror_path:
        our_paths.add(mirror_path)
    st = states[path] = State(ui)
    held = set()  # non-middle buttons we're currently holding down virtually
    accel = PointerAccel(dev)
    # This report's raw motion, and whether a scroll takes it: applied at
    # its SYN_REPORT, through the mouse's acceleration, as libinput would.
    frame = [0, 0, False]
    log.info("grabbed %s (%s)", dev.name, path)
    try:
        async for ev in dev.async_read_loop():
            if (RELEASE_BLACKLISTED and ev.type == e.EV_SYN
                    and ev.code == e.SYN_REPORT and focus.releases
                    and _idle(st, held)):
                ui.syn()  # finish the report already forwarded
                await _hand_over(dev, st, focus, accel, frame)
                continue
            # CLICK_TO_LOCK runs a locked scroll (and the click that stops
            # it) through the toggle handler; idle clicks take the hold path.
            locked = (CLICK_TO_LOCK
                      and (st.toggled or st.eat_release is not None))
            if ((TOGGLE_MODE or locked)
                    and ev.type == e.EV_KEY and _is_button(ev.code)):
                if _toggle_key(ev, st, ui, focus, notifier):
                    continue
                # An unrelated button while idle: fall through and forward it.
            elif ev.type == e.EV_KEY and ev.code == e.BTN_MIDDLE:
                if ev.value == 1:
                    if focus.blocked or _modifier_held():
                        # A blacklisted app owns middle-drag, or a modifier
                        # is down (a shortcut, Ctrl+click, ...); pass the
                        # button straight through, held state and all.
                        st.passthrough = True
                        log.debug("middle press passed through (%r focused)",
                                  next(iter(focus.by_client.values()), ""))
                        ui.write(e.EV_KEY, e.BTN_MIDDLE, 1)
                    else:
                        st.press()
                elif ev.value == 0:
                    if st.passthrough:
                        st.passthrough = False
                        ui.write(e.EV_KEY, e.BTN_MIDDLE, 0)
                    else:
                        st.release_pending = True
                continue
            if ev.type == e.EV_REL and ev.code in (e.REL_X, e.REL_Y):
                frame[0 if ev.code == e.REL_X else 1] += ev.value
                if st.release_pending:
                    # Motion sharing the release report happened after the
                    # button release; it must not move past the ghost.
                    continue
                if st.release_frozen_until:
                    if time.monotonic() < st.release_frozen_until:
                        continue
                    st.release_frozen_until = 0.0
                if st.toggled:
                    # Toggle mode: track distance from the origin but let the
                    # motion through, so the cursor follows the hand like
                    # Windows autoscroll. With the scroll cursor on, the
                    # pointer stays pinned like a hold-drag and the ghost
                    # follows the hand instead.
                    frame[2] = True
                    if not _anchors_toggle():
                        ui.write(ev.type, ev.code, ev.value)
                    continue
                if st.pending or st.active:
                    # Hold-drag: swallow cursor motion so the pointer stays
                    # anchored at the press point. Scroll events then keep
                    # hitting the original window instead of whatever the
                    # cursor would have drifted over.
                    frame[2] = True
                    continue
            if ev.type == e.EV_SYN and ev.code == e.SYN_REPORT and (
                    frame[0] or frame[1]):
                ax, ay = accel.apply(frame[0], frame[1],
                                     ev.sec * 1_000_000 + ev.usec)
                if frame[2] and (st.scrolling or st.pending):
                    st.dx = _clamp(st.dx + ax)
                    st.dy = _clamp(st.dy + ay)
                    if SCREEN_BOUNDS is not None:
                        x0, x1, y0, y1 = SCREEN_BOUNDS
                        st.dx = _in_bounds(st.dx, x0, x1)
                        st.dy = _in_bounds(st.dy, y0, y1)
                    if GHOST_CURSOR and (st.active or (st.toggled
                                                       and _anchors_toggle())):
                        notifier.ghost(True)
                        notifier.pos(st.dx * GHOST_SCALE,
                                     st.dy * GHOST_SCALE)
                frame[:] = [0, 0, False]
            if ev.type == e.EV_SYN:
                if ev.code == e.SYN_DROPPED:
                    _resync(ui, dev, held, st)
                elif st.release_pending:
                    was_click = _finish_release(st, ui, notifier)
                    if was_click and CLICK_TO_LOCK:
                        # A click that never left the dead zone locks
                        # autoscroll on; the next click stops it.
                        st.begin_toggle()
                        log.debug("click lock scroll started")
                    elif was_click:
                        ui.write(e.EV_KEY, e.BTN_MIDDLE, 1)
                        ui.syn()
                        ui.write(e.EV_KEY, e.BTN_MIDDLE, 0)
                        ui.syn()
                else:
                    ui.syn()
            elif ev.type in (e.EV_KEY, e.EV_REL):
                if ev.type == e.EV_KEY:
                    if ev.value == 1:
                        held.add(ev.code)
                    elif ev.value == 0:
                        held.discard(ev.code)
                ui.write(ev.type, ev.code, ev.value)
    except OSError:
        pass  # device unplugged
    finally:
        # Don't leave a button stuck down on the virtual device if the real
        # one vanished mid-press.
        if held or st.passthrough:
            for code in held:
                ui.write(e.EV_KEY, code, 0)
            if st.passthrough:
                ui.write(e.EV_KEY, e.BTN_MIDDLE, 0)
            ui.syn()
        st.reset()
        if mirror_path:
            our_paths.discard(mirror_path)
        try:
            ui.close()
        except OSError:
            pass
        try:
            dev.close()
        except OSError:
            pass
        states.pop(path, None)
        tasks.pop(path, None)
        log.info("released %s", path)


def is_mouse(dev):
    if PHYS_MARKER in (dev.phys or ""):
        return False  # one of our own uinput mirrors
    caps = dev.capabilities()
    keys = caps.get(e.EV_KEY, ())
    rels = caps.get(e.EV_REL, ())
    # EV_ABS capabilities are (code, AbsInfo) pairs; pull out the codes.
    abs_codes = {a[0] if isinstance(a, tuple) else a
                 for a in caps.get(e.EV_ABS, ())}
    # A plain relative mouse: middle button + both relative axes. Requiring
    # REL_X *and* REL_Y is what excludes keyboards that expose a stray
    # BTN_*/REL_X capability through a media or consumer-control collection
    # (e.g. the Razer BlackWidow), which we were wrongly grabbing before.
    # Exclude only devices with a pointing absolute axis (touchpads,
    # touchscreens, tablets); a stray unrelated ABS axis on a gaming mouse or
    # receiver is fine.
    return (e.BTN_MIDDLE in keys
            and e.REL_X in rels
            and e.REL_Y in rels
            and e.ABS_X not in abs_codes
            and e.ABS_MT_POSITION_X not in abs_codes)


def is_keyboard(dev):
    """True for anything you could type on.

    Deliberately broad: if a device can produce letters, midscroll stays
    away from it unless ALLOW_KEYBOARDS says otherwise, so no config can
    quietly point a root daemon at your typing.
    """
    keys = set(dev.capabilities().get(e.EV_KEY, ()))
    return all(k in keys for k in KEYBOARD_KEYS)


def device_matches(dev, path, spec):
    """True if one device spec names this device.

    Three forms: a /dev/input path (including the stable by-id and by-path
    symlinks), "vendor:product" in hex, or a case-insensitive part of the
    device name. The spec is never opened - it is only ever compared
    against nodes the daemon has already enumerated and opened itself - so
    a spec cannot steer us into opening a path of its choosing, and there
    is no check-then-open race.
    """
    kind = spec_kind(spec)
    if kind == "path":
        return os.path.realpath(spec) == path
    if kind == "id":
        vendor, product = spec.split(":")
        return (dev.info.vendor == int(vendor, 16)
                and dev.info.product == int(product, 16))
    return spec.lower() in (dev.name or "").strip().lower()


def decide_device(dev, path):
    """(grab?, reason) for one device. The one place that decides.

    Order matters: our own mirrors and keyboards are refused before the
    config lists are consulted, so no spec can reach either.
    """
    if PHYS_MARKER in (dev.phys or ""):
        return False, "midscroll's own mirror"
    if is_keyboard(dev) and not ALLOW_KEYBOARDS:
        return False, ("keyboard-class device; set ALLOW_KEYBOARDS in "
                       f"{CONFIG_PATH} to allow it")
    ignored = next((s for s in IGNORE_DEVICES
                    if device_matches(dev, path, s)), None)
    forced = next((s for s in EXTRA_DEVICES
                   if device_matches(dev, path, s)), None)
    if ignored is not None:
        return False, f"ignored by {ignored!r}"
    if forced is not None:
        return True, f"forced by {forced!r}"
    if is_mouse(dev):
        return True, "detected as a mouse"
    return False, "not a mouse"


def want_device(dev, path, our_paths):
    """Whether to grab a device, logging every decision worth knowing."""
    if path in our_paths:
        return False  # one of our own mirrors, before its phys is known
    grab, reason = decide_device(dev, path)
    name = (dev.name or "").strip()
    if grab:
        if reason != "detected as a mouse":
            log.info("using %s (%s): %s", name, path, reason)
    elif any(device_matches(dev, path, s) for s in EXTRA_DEVICES):
        # Asked for by the config but refused: always say why.
        log.warning("refusing %s (%s): %s", name, path, reason)
    else:
        log.debug("ignoring %s (%s): %s", name, path, reason)
    return grab


def stable_specs():
    """Map each /dev/input/eventN to its most stable identifier.

    The by-id and by-path symlinks survive reboots and renumbering, which
    plain eventN does not, so they are what --list-devices recommends and
    what the settings GUI writes.
    """
    specs = {}
    for directory in (DEV_DIR + "/by-path", DEV_DIR + "/by-id"):
        try:
            names = os.listdir(directory)
        except OSError:
            continue
        for name in sorted(names):
            link = os.path.join(directory, name)
            target = os.path.realpath(link)
            if target.startswith(DEV_DIR + "/event"):
                specs[target] = link  # by-id listed last, so it wins
    return specs


def report_devices():
    """Print every input device, its identifier and what midscroll does."""
    if os.geteuid() != 0:
        print("note: run this as root to see every device\n",
              file=sys.stderr)
    specs = stable_specs()

    def event_num(path):
        digits = "".join(c for c in os.path.basename(path) if c.isdigit())
        return int(digits) if digits else 0

    for path in sorted(list_devices(), key=event_num):
        try:
            dev = InputDevice(path)
        except OSError as err:
            print(f"{path}\n    cannot open: {err}\n")
            continue
        try:
            info = dev.info
            grab, reason = decide_device(dev, path)
            print(f"{path}  {info.vendor:04x}:{info.product:04x}  "
                  f"{(dev.name or '').strip()}")
            print(f"    spec: {specs.get(path, path)}")
            print(f"    {'used' if grab else 'not used'}: {reason}\n")
        finally:
            dev.close()


async def main():
    focus = FocusFilter()
    notifier = Notifier(focus)
    await notifier.start()
    states = {}
    tasks = {}
    seen = set()
    our_paths = set()  # event nodes of our own uinput mirrors, never grabbed
    if not phys_roundtrips():
        log.warning("uinput phys marker did not round-trip; relying on "
                    "device-path tracking to skip our own mirrors")
    tick_task = asyncio.create_task(ticker(states, notifier, focus))
    # Opened now, so KWin has it set up before the first snap needs it.
    warp = _warp_device()
    if warp is not None and warp.device is not None:
        our_paths.add(warp.device.path)
    log.info("running")
    try:
        while True:
            # Hotplug: probe only paths we have never examined. Non-mouse
            # devices are remembered and never reopened (repeatedly opening
            # every input device caused visible input hiccups); a path is
            # forgotten when it disappears, so replugging re-probes it. Our
            # own mirror nodes are skipped so we never grab what we emit.
            #
            # A mouse we are pumping is tracked by `tasks`, not `seen`, so a
            # node is probed again as soon as its pump ends. Otherwise a
            # device that comes back on the same event node within one poll
            # - a fast replug - stays in `seen` forever, and the mouse is
            # never grabbed again until the daemon is restarted.
            paths = set(list_devices())
            seen &= paths
            our_paths &= paths
            for path in sorted(paths - seen - tasks.keys() - our_paths):
                try:
                    dev = InputDevice(path)
                except OSError:
                    seen.add(path)  # don't reopen it on every poll
                    continue
                if not want_device(dev, path, our_paths):
                    seen.add(path)
                    dev.close()
                    continue
                if len(tasks) >= MAX_GRABBED:
                    # A bad config (or a very odd machine) must not have us
                    # exclusively grab the whole input stack. Replug a
                    # device to have it reconsidered.
                    log.warning("already grabbing %d devices; skipping %s",
                                MAX_GRABBED, path)
                    seen.add(path)
                    dev.close()
                    continue
                tasks[path] = asyncio.create_task(
                    pump(path, dev, states, tasks, focus, our_paths, notifier))
            await asyncio.sleep(2)
    finally:
        tick_task.cancel()
        for t in list(tasks.values()):
            t.cancel()


def _float_arg(key):
    def parse(text):
        try:
            val = float(text)
        except ValueError:
            raise argparse.ArgumentTypeError(f"{text!r} is not a number")
        err = validate(key, val)
        if err:
            raise argparse.ArgumentTypeError(f"{key} {err}")
        return val
    return parse


# CLI flag -> (config key, help text); dest is the key lowercased.
CLI_FLOATS = {
    "--deadzone-px": ("DEADZONE_PX", "per-axis dead zone in pixels"),
    "--speed-mult": ("SPEED_MULT", "overall speed multiplier"),
    "--speed-exp": ("SPEED_EXP", "speed curve exponent"),
    "--max-px-per-sec": ("MAX_PX_PER_SEC", "scroll speed safety cap"),
    "--px-per-notch": ("PX_PER_NOTCH",
                       "pixels one wheel notch scrolls in your apps"),
    "--max-drag-px": ("MAX_DRAG_PX", "cap on effective drag distance"),
    "--tick-hz": ("TICK_HZ", "scroll event rate"),
    "--ghost-scale": ("GHOST_SCALE",
                      "ghost-cursor travel per unit of mouse motion"),
}


def parse_args(argv=None):
    p = argparse.ArgumentParser(
        prog="midscroll",
        description="Windows-style middle-button drag autoscroll daemon.",
        epilog=f"Defaults come from {CONFIG_PATH}; command-line options "
               "override it for this run.")
    p.add_argument("--version", action="version",
                   version=f"midscroll {VERSION}")
    p.add_argument("--config", default=CONFIG_PATH, metavar="PATH",
                   help=f"config file to read (default: {CONFIG_PATH})")
    p.add_argument("--debug", action="store_true",
                   help="log debug detail (device probing, focus changes, "
                        "scroll starts)")
    p.add_argument("--natural", action=argparse.BooleanOptionalAction,
                   default=None, help="invert the scroll direction")
    p.add_argument("--toggle-mode", action=argparse.BooleanOptionalAction,
                   default=None, dest="toggle_mode",
                   help="click to start/stop autoscroll (Windows-Explorer "
                        "style) instead of hold-and-drag")
    p.add_argument("--desktop", action=argparse.BooleanOptionalAction,
                   default=None, dest="desktop_scroll",
                   help="also autoscroll over the desktop and panels "
                        "(default: off, so they are left alone)")
    p.add_argument("--ghost-cursor", action=argparse.BooleanOptionalAction,
                   default=None, dest="ghost_cursor",
                   help="tell the session helper where to draw a ghost "
                        "cursor while dragging (default: on)")
    p.add_argument("--snap-cursor", action=argparse.BooleanOptionalAction,
                   default=None, dest="snap_cursor",
                   help="warp the anchored cursor to the ghost position "
                        "once a drag-scroll ends (default: on)")
    p.add_argument("--blacklist", metavar="APPS", default=None,
                   help="comma-separated window-class substrings over which "
                        "midscroll pauses (default: "
                        f"\"{', '.join(BLACKLIST)}\"; pass '' to disable)")
    p.add_argument("--extra-device", metavar="SPEC", action="append",
                   default=None, dest="extra_devices",
                   help="grab this device even if it isn't detected as a "
                        "mouse; a /dev/input path, hex vendor:product, or "
                        "part of the device name. Repeatable; replaces the "
                        "configured list. See --list-devices")
    p.add_argument("--ignore-device", metavar="SPEC", action="append",
                   default=None, dest="ignore_devices",
                   help="never grab this device, in the same forms as "
                        "--extra-device. Repeatable; replaces the "
                        "configured list")
    p.add_argument("--list-devices", action="store_true",
                   help="list every input device with its identifier and "
                        "what midscroll would do with it, then exit")
    for flag, (key, help_text) in CLI_FLOATS.items():
        p.add_argument(flag, dest=key.lower(), type=_float_arg(key),
                       default=None, metavar="N",
                       help=f"{help_text} (default: {globals()[key]:g})")
    return p.parse_args(argv)


def cli():
    args = parse_args()
    logging.basicConfig(
        level=logging.DEBUG if args.debug else logging.INFO,
        format="%(levelname)s: %(message)s")
    load_config(args.config)
    for key in FLOAT_KEYS:
        val = getattr(args, key.lower())
        if val is not None:
            globals()[key] = val
    if args.natural is not None:
        globals()["NATURAL"] = args.natural
    if args.toggle_mode is not None:
        globals()["TOGGLE_MODE"] = args.toggle_mode
    if args.desktop_scroll is not None:
        globals()["DESKTOP_SCROLL"] = args.desktop_scroll
    if args.ghost_cursor is not None:
        globals()["GHOST_CURSOR"] = args.ghost_cursor
    if args.snap_cursor is not None:
        globals()["SNAP_CURSOR_ON_RELEASE"] = args.snap_cursor
    if args.blacklist is not None:
        globals()["BLACKLIST"] = parse_blacklist(args.blacklist)
    for key, specs in (("EXTRA_DEVICES", args.extra_devices),
                       ("IGNORE_DEVICES", args.ignore_devices)):
        if specs is not None:
            globals()[key] = validate_devices(specs)
    if args.list_devices:
        report_devices()
        return
    log.debug("tunables: %s NATURAL=%s TOGGLE_MODE=%s DESKTOP_SCROLL=%s "
              "GHOST_CURSOR=%s SNAP_CURSOR=%s ALLOW_KEYBOARDS=%s BLACKLIST=%s "
              "EXTRA_DEVICES=%s IGNORE_DEVICES=%s",
              " ".join(f"{k}={globals()[k]:g}" for k in sorted(FLOAT_KEYS)),
              NATURAL, TOGGLE_MODE, DESKTOP_SCROLL, GHOST_CURSOR,
              SNAP_CURSOR_ON_RELEASE, ALLOW_KEYBOARDS, BLACKLIST,
              EXTRA_DEVICES, IGNORE_DEVICES)
    asyncio.run(main())


if __name__ == "__main__":
    cli()

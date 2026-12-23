# -*- coding: utf-8 -*-
"""맥 러너에서 홈 화면을 찍는다 — 사가 제보(띠 어긋남·닉네임 쏠림·하트
깨짐)를 눈으로 보려고 (지뢰 24 — 화면은 찍어야 안다).

    python3 mac_home_shot.py parts_saga

가짜 사람을 넣고(서버 안 씀) 카드/심플/전체 보기를 창째 캡처해
shots/*.png 로 남긴다. 워크플로가 아티팩트로 올린다.
자기 창 캡처(CGWindowListCreateImage)는 러너에서 된다 — 남의 창만
권한으로 막힌다 (진단 로그로 확인).
"""
import os
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
CHAR = sys.argv[1] if len(sys.argv) > 1 else "parts_saga"

import mascot as M                    # noqa: E402

M.Mascot._room_tick = lambda self, now: None      # 서버는 안 건드린다

OUT = os.path.join(HERE, "shots")
os.makedirs(OUT, exist_ok=True)

PEOPLE = [
    {"slot": "parts_saga", "n": "사가", "lv": 35, "ti": "그리는 사람",
     "t": 171, "s": "work", "p": 1.0, "a": "pen",
     "sg": {"u": "https://youtu.be/aqz-KE-bpKQ", "t": "테스트 곡", "lk": 3},
     "m": "안녕!"},
    {"slot": "parts_dororong_gift", "n": "도로롱", "lv": 57, "ti": "밤샘러",
     "t": 120, "s": "work", "p": 0.6, "a": "key",
     "sg": {"u": "https://youtu.be/M7lc1UVf-VE", "t": "노래 둘", "lk": 12}},
    {"slot": "parts_gippo", "n": "기뽀", "lv": 2, "ti": "새싹", "t": 40,
     "s": "sleep", "p": 0.1, "a": ""},
    {"slot": "parts_hadok", "n": "하독", "lv": 11, "ti": "첫 붓",
     "t": 66, "s": "work", "p": 0.3, "a": "pen"},
    {"slot": "parts_junsa", "n": "준사", "lv": 21, "ti": "화가",
     "t": 15, "s": "work", "p": 0.2, "a": "key", "off": True},
]


class Net:
    ok_at = time.time()
    idle = False
    calls = 1

    def send(self, *_a, **_k):
        pass

    def drain(self):
        return list(PEOPLE), []

    def push(self, *_a):
        pass

    def wake(self):
        pass


def grab_window(win, path):
    """그 Tk 창 하나만 캡처해 PNG 로 (자기 창은 러너에서도 된다)."""
    try:
        import Quartz
        from Quartz import (CGWindowListCopyWindowInfo, CGRectNull,
                            kCGWindowListOptionOnScreenOnly,
                            kCGNullWindowID)
        win.update_idletasks()
        wx, wy = win.winfo_rootx(), win.winfo_rooty()
        ww, wh = win.winfo_width(), win.winfo_height()
        infos = CGWindowListCopyWindowInfo(
            kCGWindowListOptionOnScreenOnly, kCGNullWindowID) or []
        pid = os.getpid()
        best = None
        for it in infos:
            if int(it.get("kCGWindowOwnerPID", -1)) != pid:
                continue
            b = it.get("kCGWindowBounds") or {}
            if abs(b.get("Width", 0) - ww) < 40 and \
                    abs(b.get("Height", 0) - wh) < 80:
                best = int(it["kCGWindowNumber"])
        if best is None:
            print("!! 창 번호 못 찾음 (%dx%d)" % (ww, wh))
            return False
        img = Quartz.CGWindowListCreateImage(
            CGRectNull, Quartz.kCGWindowListOptionIncludingWindow, best,
            Quartz.kCGWindowImageBoundsIgnoreFraming)
        if img is None:
            print("!! 캡처 실패")
            return False
        from Quartz import CIImage, CIContext
        w9 = Quartz.CGImageGetWidth(img)
        h9 = Quartz.CGImageGetHeight(img)
        # CGImage → PNG (ImageIO)
        from Quartz import (CGImageDestinationCreateWithURL,
                            CGImageDestinationAddImage,
                            CGImageDestinationFinalize)
        from Foundation import NSURL
        url = NSURL.fileURLWithPath_(path)
        dest = CGImageDestinationCreateWithURL(url, "public.png", 1, None)
        CGImageDestinationAddImage(dest, img, None)
        okd = CGImageDestinationFinalize(dest)
        print("캡처 %s %dx%d → %s" % ("성공" if okd else "실패",
                                      w9, h9, os.path.basename(path)))
        return bool(okd)
    except Exception as e:
        print("!! grab_window %r" % e)
        return False


m = M.Mascot(char_dir=CHAR)
m.can_talk = False
m.us["room_on"] = True
m.room_net = Net()
m.room_people = list(PEOPLE)
m.root.update()
m._room_open()
for _ in range(30):
    m.root.update()
    time.sleep(0.03)

for view in (0, 1, 2):
    m.us["room_view"] = view
    m._room_key_last = None
    m._room_size = (0, 0)
    try:
        m._safe("room_draw", m._room_draw)
    except Exception as e:
        print("draw 실패", view, repr(e))
    for _ in range(25):
        m.root.update()
        time.sleep(0.03)
    if m.room_win is not None:
        grab_window(m.room_win, os.path.join(OUT, "home_view%d.png" % view))

# 모두의 플레이리스트 패널 — 재생바(재생 조작 줄)가 뜨는지 (사가 제보)
try:
    m.us["room_view"] = 0
    m._pl_open = True
    m._room_key_last = None
    m._safe("room_draw", m._room_draw)
    for _ in range(25):
        m.root.update()
        time.sleep(0.03)
    print("_yt_on:", m._yt_on(), "| _yt_avail:", getattr(m, "_yt_avail", "?"))
    if m.room_win is not None:
        grab_window(m.room_win, os.path.join(OUT, "home_playlist.png"))
except Exception as e:
    print("플레이리스트 캡처 실패 %r" % e)

print("끝 — shots/:", sorted(os.listdir(OUT)))
m.close()

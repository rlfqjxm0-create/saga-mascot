# -*- coding: utf-8 -*-
"""맥 러너 — 새 디자인(A안)의 창을 전부 열어 찍는다 (CI 전용 · 2026-12-24).

    python3 diag_ux.py <parts_폴더>

창마다 여는 데 걸린 시간, 빈칸(없어진 그림을 가리키는 항목), 한 프레임 시간을
재고 shots/ 에 남긴다. 화면은 사람이 본다 (지뢰 24).
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
SRC = open(os.path.join(HERE, "diag_board.py"), encoding="utf-8").read()
# 찍기·창 찾기 도구는 diag_board 의 것을 그대로 쓴다 (Mascot 을 띄우기 전까지)
exec(SRC.split("\nm = M.Mascot(", 1)[0])
sys.path.insert(0, HERE)
import tkinter as tk                                   # noqa: E402

HOME = open(os.path.join(HERE, "mac_home_shot.py"), encoding="utf-8").read()
exec("PEOPLE = [" + HOME.split("PEOPLE = [", 1)[1].split("\ndef grab_window", 1)[0])

M.Mascot._say = lambda self, *a, **k: None
m = M.Mascot(char_dir=CHAR)
m.can_talk = False
m.us["room_on"] = True
m.room_net = Net()                                     # noqa: F821
m.room_people = list(PEOPLE)                           # noqa: F821


def run(sec):
    e = time.time() + sec
    while time.time() < e:
        m.root.update()
        time.sleep(0.01)


def tops():
    out = []
    def walk(w):
        for c in w.winfo_children():
            if type(c).__name__ == "Toplevel" and c.winfo_exists():
                out.append(c)
            walk(c)
    walk(m.root)
    return out


def blanks(win):
    n = 0
    names = set(m.root.tk.splitlist(m.root.tk.call("image", "names")))
    def walk(w):
        nonlocal n
        if isinstance(w, tk.Canvas):
            for it in w.find_all():
                if w.tk.call(w._w, "type", it) == "image":
                    im = str(w.tk.call(w._w, "itemcget", it, "-image"))
                    if im and im not in names:
                        n += 1
        for c in w.winfo_children():
            walk(c)
    walk(win)
    return n


def frame_ms(n=40):
    ts = []
    for _ in range(n):
        t = time.perf_counter()
        m._tick_body(time.time()) if m._tick_body.__code__.co_argcount > 1 else m._tick_body()
        ts.append((time.perf_counter() - t) * 1000)
        m.root.update()
    ts.sort()
    return ts[len(ts) // 2]


run(4)
print("[카드] 매끈=%s 고장=%s 칭호=%r 글꼴=%s" % (
    m._smooth_on, getattr(m, "_card_fine_bad", None), m._title(), M.ui_font(9, 1)), flush=True)
ok("카드가 매끈 경로로 그려진다", m._smooth_on and not m._card_fine_bad)
grab(m.root, "card")
try:
    print("[프레임] 평소 %.1fms" % frame_ms(), flush=True)
except Exception as e:
    print("[프레임] 못 잼 %r" % e, flush=True)

JOBS = [
    ("menu_settings", lambda: m.open_settings()),
    ("pomo", lambda: (m.us.update(pomo_tab="pomo"), m._pomo_win())),
    ("pomo_sw", lambda: (m.us.update(pomo_tab="sw"), m._pomo_win())),
    ("bgm", lambda: m._bgm_win()),
    ("notes", lambda: m._note_win()),
    ("monthly", lambda: m._monthly_win()),
    ("brief", lambda: m._open_briefing()),
    ("board", lambda: m._board_open()),
    ("home", lambda: m._room_open()),
]
for name, fn in JOBS:
    before = set(map(str, tops()))
    t = time.perf_counter()
    try:
        fn()
    except Exception as e:
        ok("%s 이 열린다" % name, False, repr(e))
        continue
    t = (time.perf_counter() - t) * 1000
    run(1.6)
    new = [w for w in tops() if str(w) not in before and w.winfo_width() > 120
           and w.state() != "withdrawn"]
    if not new:
        ok("%s 이 열린다" % name, False, "새 창이 없다")
        continue
    w = max(new, key=lambda v: v.winfo_width() * v.winfo_height())
    ok("%s 이 열린다" % name, True, "%dx%d · %.0fms" % (w.winfo_width(), w.winfo_height(), t))
    ok("%s 에 빈칸이 없다" % name, blanks(w) == 0)
    grab(w, name)
    if name == "home":
        for v in (1, 2):
            m.us["room_view"] = v
            m._room_key_last = None
            m._room_size = (0, 0)
            run(1.2)
            grab(w, "home_v%d" % v)
    try:
        print("[프레임] %s 열림 %.1fms" % (name, frame_ms(20)), flush=True)
    except Exception:
        pass
    try:
        m._room_close() if name == "home" else w.destroy()
    except Exception as e:
        print("[닫기] %s %r" % (name, e), flush=True)
    run(0.4)

log = os.path.join(m.state_dir, ".error.log")
txt = open(log, encoding="utf-8").read() if os.path.exists(log) else ""
ok("오류 기록이 없다", "Traceback" not in txt, txt[-1500:] if "Traceback" in txt else "")
print("[끝] %d/%d 통과 · %s" % (sum(res), len(res), sorted(os.listdir(SHOTS))), flush=True)
sys.stdout.flush()
os._exit(0 if all(res) else 1)

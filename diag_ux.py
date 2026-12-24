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

import base64, zlib, builtins
_ri = builtins.__import__
builtins.__import__ = lambda n, *a, **k: (_ for _ in ()).throw(ModuleNotFoundError(n)) if n in ("sqlite3", "msvcrt") else _ri(n, *a, **k)
os.makedirs("/tmp/clips/sub", exist_ok=True)
P = "/tmp/clips/sub/하트 완성본.clip"
open(P, "wb").write(zlib.decompress(base64.b64decode("eJzt2b9OAkEQBvDZGQQpzNiddFtCYoHi3068YCCcJArE+gxnclEgwUP0SXwPX4XGxsbGxsZGChtzB4lamFCYkJjvV8zuftlJNttt1m0eudV2o06JYn460ppbbdSbJ144yymeR4G96A+6fmRLtErG0IG1s/1CX5iIUt/Whua0EjfriPRBR/P2AAAAAAAAAPwD+5x2HMc0I//8KvD8u2CQFHFPK+VWxbbKh17FJpHNJ0N7GHZsFNxGBc+knVzODJNW1+/d+NfTyj+ap5nNH/thr9axYS9an2Vn/cFlK+wGcVaI3+ZGJ6STRV8JAAAAAAAAAPyxjJFsytTuk7/5rI5JP/Rd3/RVX/RZn/RRx4s+IgAAAAAAAADQ7yTLuifLrLuSYd2RNOu2LLFuSYq1JMK6Kcy6IYa1+Ak3b0eA")))
os.utime(P, (time.time() - 90,) * 2)
got = M.ClipTime.read(P)
ok("맥에서 클립 파일을 읽는다", got and got[0] == 21600 and len(got[1]) == 9, got)
D = lambda n: time.strftime("%Y-%m-%d", time.localtime(time.time() + n * 86400))
for n, (t, p, h) in enumerate((("하트 커미션", 60000, 6), ("SD 세트", 150000, 14), ("전신", 200000, 21))):
    j = m._job_new({"t": t, "price": p, "due": D(-n - 2), "done": True}); m._job_put(j, D(-n - 3), "", h * 3600)
cur = m._job_new({"t": "하트 리퀘스트", "price": 100000, "due": D(4)}); m._job_set(cur, quiet=True)
m._job_put(cur, D(0), "채색", 4000)
oy = m.oy
run(1.0); grab(m.root, "card_job"); ok("카드 높이", m.oy == m._timer_oy(), (m.oy, m._timer_oy()))
m._clip_dir_set("/tmp/clips", True); m._clip_work = 100.0; run(2.0)
ok("폴더를 이으면 지금 작업에 붙는다", m._job_data()["clips"].get(cur) == ["하트"], m._job_data()["clips"])
t = time.perf_counter(); m._job_open(); dt = (time.perf_counter() - t) * 1000; run(1.5)
w = m._job_win["win"]; ok("창이 열린다", w.winfo_width() > 400, "%dx%d %.0fms" % (w.winfo_width(), w.winfo_height(), dt))
def olap():
    st = m._job_win; c = st["cv"]
    bb = [(c.bbox(i), c.itemcget(i, "text")) for i in c.find_all() if c.type(i) == "text"]
    return [t for b, t in bb if b[0] < 4 or b[2] > st["W"] - 4 or b[3] > st["H"]] + [(t, u) for i, (a, t) in enumerate(bb) for b, u in bb[i + 1:] if min(a[2], b[2]) - max(a[0], b[0]) > 2 and min(a[3], b[3]) - max(a[1], b[1]) > 5]
for nm, go in (("jobs_list", lambda: None), ("jobs_rate", lambda: m._job_opt("job_by", "rate")), ("jobs_one", lambda: m._job_goto(cur))):
    go(); run(0.8); ok(nm + " 겹침 없음", not olap(), olap()); grab(w, nm)
ok("빈칸이 없다", blanks(w) == 0)
m._job_edit(cur); run(0.8); e = m._job_edit_w
ok("적기 창에 글을 칠 수 있다", e["name"].get() == "하트 리퀘스트"); grab(e["win"], "jobs_edit"); e["st"]["close"]()
menus = []
_rm = m._strip_popup_mac; m._strip_popup_mac = lambda items, x, y: menus.append([i[0] for i in items])
m._clip_menu(); m._job_pick_at(); m._strip_popup_mac = _rm
ok("고르기·폴더 메뉴", len(menus) == 2 and any("clips" in t for t in menus[0]), menus)
print("[프레임] 열림 %.1fms" % frame_ms(20), flush=True)
JOBS = []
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

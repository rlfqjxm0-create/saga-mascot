# -*- coding: utf-8 -*-
"""맥 러너 — 마이 보드를 실제로 열어 본다 (CI 전용 · 2026-09-27).

    python3 diag_board.py <parts_폴더>

  · 우클릭 메뉴에 '마이 보드'가 있는가 · 창이 열리는가
  · 보드 글꼴(SUIT)이 등록됐고 굵기 셋이 제 얼굴로 그려지는가 (Tk 폭 = PIL 폭)
  · 보드 탭(꾸민 것 포함)·꾸미기·달력(월·주·목록)·일정 창·글 입력 창·환경설정이 그려지는가
  · 글자끼리 겹치지 않는가 · 그리기 시간·CPU·메모리
화면은 shots/ 에 남긴다 (아티팩트로 내려받아 윈도우 판과 견준다).
"""
import os
import resource
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
CHAR = ([a for a in sys.argv[1:] if not a.startswith("--")] or ["parts_saga"])[0]
SHOTS = os.path.join(HERE, "shots")
os.makedirs(SHOTS, exist_ok=True)

import mascot as M                                    # noqa: E402
from PIL import Image, ImageFont                      # noqa: E402

M.Mascot._room_tick = lambda self, now: None
M.Mascot._gest_schedule = lambda self, now: None
res = []


def ok(name, cond, note=""):
    res.append(bool(cond))
    print("[보드] %s %s  %s" % ("OK  " if cond else "실패", name, note), flush=True)


def rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1048576.0


def own_windows():
    from Quartz import (CGWindowListCopyWindowInfo, kCGWindowListOptionAll, kCGNullWindowID)
    out = []
    for it in CGWindowListCopyWindowInfo(kCGWindowListOptionAll, kCGNullWindowID) or []:
        if int(it.get("kCGWindowOwnerPID", -1)) != os.getpid():
            continue
        b = it.get("kCGWindowBounds") or {}
        out.append((int(it["kCGWindowNumber"]), int(b.get("X", 0)), int(b.get("Y", 0)),
                    int(b.get("Width", 0)), int(b.get("Height", 0)),
                    bool(it.get("kCGWindowIsOnscreen", False))))
    return out


def grab(tkwin, name):
    try:
        import Quartz
        from Foundation import NSURL
        tkwin.update_idletasks()
        ww, wh = tkwin.winfo_width(), tkwin.winfo_height()
        wx, wy = tkwin.winfo_rootx(), tkwin.winfo_rooty()
        best = None
        for num, x, y, w, h, on in own_windows():
            if abs(w - ww) <= 4 and 0 <= h - wh <= 60 and on:       # 표시줄만큼 더 높다
                d = abs(x - wx) + abs(y - wy)
                if best is None or d < best[0]:
                    best = (d, num)
        if best is None:
            print("[찍기] %s — 창을 못 찾음 (%dx%d) · %s" % (name, ww, wh, own_windows()), flush=True)
            return None
        img = Quartz.CGWindowListCreateImage(
            Quartz.CGRectNull, Quartz.kCGWindowListOptionIncludingWindow, best[1],
            Quartz.kCGWindowImageBoundsIgnoreFraming)
        if img is None:
            print("[찍기] %s — 캡처 실패" % name, flush=True)
            return None
        path = os.path.join(SHOTS, name + ".png")
        dest = Quartz.CGImageDestinationCreateWithURL(
            NSURL.fileURLWithPath_(path), "public.png", 1, None)
        Quartz.CGImageDestinationAddImage(dest, img, None)
        Quartz.CGImageDestinationFinalize(dest)
        im = Image.open(path).convert("RGB")
        print("[찍기] %s %dx%d (창 %dx%d)" % (name, im.width, im.height, ww, wh), flush=True)
        return im
    except Exception as e:
        print("[찍기] %s 실패 %r" % (name, e), flush=True)
        return None


print("[보드] Mascot 생성 (%s) · 등록한 글꼴 %s" % (CHAR, None), flush=True)
m = M.Mascot(char_dir=CHAR)
m.can_talk = False
m.cfg["feature_hints"] = False
m.root.update()
print("[보드] 등록한 글꼴 %s · tk scaling %.3f" % (M.MAC_FONTS, float(m.root.tk.call("tk", "scaling"))),
      flush=True)


def pump(s=0.3):
    t = time.time()
    while time.time() - t < s:
        m.root.update()
        time.sleep(0.01)


ok("config 에 켜져 있다 · 맥에서 열린다", bool(m.cfg.get("myhome")) and m._board_on())
lab = [str(m._menu.entrycget(i, "label")) for i in range((m._menu.index("end") or 0) + 1)
       if m._menu.type(i) != "separator"]
ok("우클릭 메뉴에 '마이 보드'·'자석 모드'가 있다", any("마이 보드" in x for x in lab)
   and any("자석 모드" in x for x in lab), [x for x in lab if "보드" in x or "자석" in x])
ok("SUIT 글꼴 셋을 등록했다", len([f for f in M.MAC_FONTS if f.startswith("SUIT-")]) == 3, M.MAC_FONTS)

import tkinter.font as tkf                             # noqa: E402
fc = m._board_face()
ok("보드 글꼴이 SUIT 다", bool(fc) and fc[1][0] == "SUIT-SemiBold.otf", fc)
TXT = "마이 보드 Board 0123 가나다라"
ws = []
for k, nm in ((False, "본문"), (True, "굵게"), (2, "제목")):
    f = m._bf(30, k)
    tw = tkf.Font(root=m.root, font=f).measure(TXT)
    px = abs(int(tkf.Font(root=m.root, font=f).actual("size"))) * float(m.root.tk.call("tk", "scaling"))
    pf = m._bd_pil_font(max(1, int(round(px))), k)
    pw = pf.getlength(TXT) if pf is not None else -1
    ws.append(tw)
    print("[보드] 글꼴 %s %s · Tk 폭 %d · PIL 폭 %.1f (px %.1f)" % (nm, f, tw, pw, px), flush=True)
    ok("글꼴 %s — Tk 와 PIL 이 같은 얼굴이다 (폭 차 1.5%% 안)" % nm, pw > 0 and abs(tw - pw) <= pw * 0.015,
       (tw, pw))
# 굵기는 **캔버스에 그려서** 잰다 — 맥의 tkfont.Font(font=튜플).measure 는 세 굵기를 같은
# 폭으로 답하지만(실측 517·517·517) 캔버스는 제 얼굴로 그린다 (516·519·523)
import tkinter as tk                                   # noqa: E402
_t9 = tk.Toplevel(m.root)
_c9 = tk.Canvas(_t9, width=900, height=260, bg="white")
_c9.pack()
cw = []
for i9, k in enumerate((False, True, 2)):
    it9 = _c9.create_text(20, 40 + i9 * 70, text=TXT, font=m._bf(30, k), anchor="w")
    _t9.update()
    b9 = _c9.bbox(it9)
    cw.append(b9[2] - b9[0])
_t9.destroy()
ok("굵기 셋이 캔버스에서 서로 다른 얼굴로 그려진다", cw[0] < cw[1] < cw[2], cw)

d = m._board_data()
os.makedirs(m._board_dir(), exist_ok=True)
im = Image.open(os.path.join(HERE, CHAR, "seat.png")).convert("RGBA")
bg = Image.new("RGBA", im.size, (255, 227, 236, 255))
bg.alpha_composite(im)
bg.convert("RGB").save(os.path.join(m._board_dir(), "p1.png"))
td = m._cal_today()
m.dues = [{"name": "커미션 마감", "date": m._cal_s(td + 3)}]
m.todos = ["러프 3장", "채색 마무리"]
d["items"] = [
    {"id": "a1", "kind": "photo", "f": "p1.png", "w": 0.26, "cap": "사가랑 합작", "x": 0.2, "y": 0.3, "a": -5, "col": "#ffd6a5"},
    {"id": "a5", "kind": "tape", "sty": "stripe", "w": 0.17, "x": 0.18, "y": 0.1, "a": -12, "col": "#9cb8ff"},
    {"id": "c1", "kind": "check", "text": "이번 주", "w": 0.25, "x": 0.52, "y": 0.36, "a": 3, "col": "#d9e9ff",
     "items": [{"t": "러프 3장", "d": 1}, {"t": "선화", "d": 1}, {"t": "채색 마무리", "d": 0}, {"t": "납품 메일", "d": 0}]},
    {"id": "a3", "kind": "note", "text": "메모\n물 자주 마시기\n손목 스트레칭!", "w": 0.24, "x": 0.82, "y": 0.42, "a": -2, "col": "#fff0a6"},
    {"id": "a4", "kind": "doodle", "text": "힘내자!", "w": 0.2, "x": 0.52, "y": 0.13, "a": -8},
    {"id": "a6", "kind": "ticket", "sty": "classic", "due": "커미션 마감", "w": 0.22, "x": 0.82, "y": 0.13, "a": 4},
]
d["guest"] = [{"n": "사가", "t": "이번 주는 채색까지 끝내기!", "at": time.time() - 190000},
              {"n": "사가", "t": "보드 너무 귀엽다", "at": time.time() - 40}]
c = m._cal_data()
y, mo, dd = m._cal_ymd(td)
A = lambda day: m._cal_s(m._cal_dn(y, mo, day))        # noqa: E731
c["events"] = [
    {"id": "e1", "name": "리듬게임 콜라보 일러스트", "cat": "c1", "s": A(1), "e": A(10), "done": False,
     "steps": [{"t": "러프", "d": A(4), "ok": True}, {"t": "선화", "d": A(8), "ok": True}, {"t": "채색", "d": A(10), "ok": False}]},
    {"id": "e4", "name": "하늘님 2인 반신", "cat": "c2", "s": A(18), "e": A(28), "done": False,
     "steps": [{"t": "러프", "d": A(20), "ok": True}, {"t": "선화", "d": A(23), "ok": True}, {"t": "채색", "d": A(28), "ok": False}]},
    {"id": "e5", "name": "러프 컨펌", "cat": "", "s": A(22), "e": A(22), "done": False, "steps": []},
]
r0 = rss()
m._board_open()
pump(0.8)
win = m._board_win
ok("창이 열린다", win is not None and bool(win.winfo_exists()) and bool(win.winfo_ismapped()))
ok("맥은 OS 표시줄을 쓴다 (글을 칠 수 있게 · 지뢰 168)", not getattr(win, "_chrome", None)
   and not bool(win.overrideredirect()))
m.root.withdraw()
m._board_draw()
pump(0.6)
cv, bcv = m._board_cv, m._board_bcv
print("[보드] 창 %dx%d · 본 캔버스 항목 %d · 무대 항목 %d"
      % (win.winfo_width(), win.winfo_height(), len(cv.find_all()), len(bcv.find_all())), flush=True)
ok("보드 탭이 그려진다", len(cv.find_all()) > 20 and len(bcv.find_all()) >= 7)


def overlaps():
    if m._board_toast_v is not None:
        m._board_toast_v = None
        m._board_draw()
    bbs = []
    for i in cv.find_all():
        if cv.type(i) == "text" and cv.itemcget(i, "text").strip():
            b = cv.bbox(i)
            if b:
                bbs.append((b, cv.itemcget(i, "text")))
    bad = []
    for a in range(len(bbs)):
        for b in range(a + 1, len(bbs)):
            (ax0, ay0, ax1, ay1), ta = bbs[a]
            (bx0, by0, bx1, by1), tb = bbs[b]
            if min(ax1, bx1) - max(ax0, bx0) > 3 and min(ay1, by1) - max(ay0, by0) > 5:
                bad.append((ta[:12], tb[:12]))
    return bad


def clipped():
    """창 밖으로 나간 글자 (글꼴이 넓어 넘친 것)."""
    W, H = win.winfo_width(), win.winfo_height()
    out = []
    for i in cv.find_all():
        if cv.type(i) == "text" and cv.itemcget(i, "text").strip():
            b = cv.bbox(i)
            if b and (b[0] < -1 or b[1] < -1 or b[2] > W + 1 or b[3] > H + 1):
                out.append((cv.itemcget(i, "text")[:12], b))
    return out


ov = overlaps()
ok("보드 탭 — 글자끼리 안 겹친다", not ov, ov[:4])
ok("보드 탭 — 글자가 창 밖으로 안 나간다", not clipped(), clipped()[:3])
s1 = grab(win, "board")
if s1 is not None:
    ok("찍은 화면에 색이 여럿이다 (빈 창이 아니다)", len(s1.resize((300, 200)).getcolors(60000) or []) > 300)
ts = []
for _ in range(12):
    t0 = time.perf_counter()
    m._board_draw()
    m.root.update_idletasks()
    ts.append((time.perf_counter() - t0) * 1000)
ts.sort()
print("[보드] 통째로 그리기 중앙 %.1fms · 최대 %.1fms" % (ts[len(ts) // 2], ts[-1]), flush=True)
ok("통째로 그리기가 150ms 안", ts[len(ts) // 2] < 150, ts[len(ts) // 2])
m._board_toggle_edit()
pump(0.6)
ok("꾸미기로 들어간다", bool(m._board_edit))
grab(win, "board_edit")
m._board_toggle_edit()
pump(0.3)

c0, w0 = time.process_time(), time.time()
pump(8.0)
idle = 100.0 * (time.process_time() - c0) / max(1e-6, time.time() - w0)
print("[보드] 보드 창을 띄워 둔 채 8초 — CPU %.0f%%" % idle, flush=True)

m._board_ui_act("tab:cal")
pump(0.6)
ok("달력 탭으로 넘어간다", m._board_tab == "cal")
for v in ("month", "week", "list"):
    m._cal_act("view:" + v)
    pump(0.4)
    txt = [cv.itemcget(i, "text") for i in cv.find_all() if cv.type(i) == "text"]
    ok("달력 %s — 그려진다 · 일정이 보인다" % v, len(cv.find_all()) > 20
       and any("하늘님" in t for t in txt), len(cv.find_all()))
    ov = overlaps()
    ok("달력 %s — 글자끼리 안 겹친다" % v, not ov, ov[:4])
    ok("달력 %s — 글자가 창 밖으로 안 나간다" % v, not clipped(), clipped()[:3])
    grab(win, "cal_" + v)
m._cal_act("view:month")
pump(0.2)

m._cal_edit("e4")
pump(0.6)
w9 = m._cal_edit_win
ok("일정 창이 열린다 (표시줄 있는 창)", w9 is not None and bool(w9.winfo_ismapped())
   and not bool(w9.overrideredirect()))
try:
    ent = m._cal_edit_w["name"]
    ent.focus_force()
    pump(0.2)
    ent.delete(0, "end")
    ent.insert(0, "맥에서 고친 이름")
    ok("일정 창의 입력 칸에 글이 들어간다", ent.get() == "맥에서 고친 이름")
except Exception as e:
    ok("일정 창의 입력 칸에 글이 들어간다", False, repr(e))
grab(w9, "dlg_event")
try:
    m._cal_edit_w["save"]()
    pump(0.4)
    ok("저장하면 일정 이름이 바뀐다", any(e9.get("name") == "맥에서 고친 이름"
                                 for e9 in m._cal_data()["events"]))
except Exception as e:
    ok("저장하면 일정 이름이 바뀐다", False, repr(e))
    try:
        m._cal_edit_st["close"]()
    except Exception:
        pass
got = []
m._board_ask("말풍선 글 — 비우면 상태 글 (그리는 중·쉬는 중)", "오늘도 화이팅", got.append, True, empty=True)
pump(0.5)
grab(m._board_ask_w["win"], "dlg_ask_multi")
m._board_ask_w["ent"].insert("end", " 맥")
m._board_ask_w["ok"]()
pump(0.3)
ok("글 입력 창 — 확인하면 글이 넘어온다", got == ["오늘도 화이팅 맥"], got)
m._board_set_open()
pump(0.8)
ok("환경설정이 열린다", m._board_set_win is not None and bool(m._board_set_win.winfo_ismapped()))
grab(m._board_set_win, "settings")
m._board_set_close()
pump(0.2)
try:
    got = m._board_clip_img()
    ok("클립보드 읽기가 터지지 않는다", True, type(got).__name__)
except Exception as e:
    ok("클립보드 읽기가 터지지 않는다", False, repr(e))

m._board_ui_act("tab:board")
pump(0.3)
r1 = rss()
for _ in range(40):
    m._board_draw()
    m.root.update_idletasks()
for v in ("cal", "board") * 6:
    m._board_ui_act("tab:" + v)
    pump(0.05)
r2 = rss()
for _ in range(40):
    m._board_draw()
    m.root.update_idletasks()
for v in ("cal", "board") * 6:
    m._board_ui_act("tab:" + v)
    pump(0.05)
r3 = rss()
print("[보드] 메모리(최대 RSS) 열기 전 %.1f → 연 뒤 %.1f → 되풀이 1 %.1f → 되풀이 2 %.1f MB"
      % (r0, r1, r2, r3), flush=True)
ok("되풀이해 그려도 메모리가 안 자란다 (둘째 바퀴 4MB 안)", r3 - r2 < 4.0, "%+.1fMB" % (r3 - r2))
m._board_close()
pump(0.3)
ok("닫힌다", not m._board_alive())
m.root.deiconify()
off = [w8 for w8, c8 in m._fail.items() if c8 >= 3]
ok("꺼진 구역 없음", not off, off)
p = os.path.join(m.state_dir, ".error.log")
try:
    with open(p, encoding="utf-8", errors="replace") as fp:
        txt = fp.read()
    print("[보드] .error.log (끝 2500자): %s" % txt[-2500:].replace("\n", " | "), flush=True)
    ok("오류 기록에 터진 자국이 없다", "Traceback" not in txt)
except Exception:
    print("[보드] .error.log 없음", flush=True)
try:
    m.close()
except Exception:
    pass
print("\n[보드] 결과: %d/%d 통과" % (sum(res), len(res)), flush=True)
sys.exit(0)

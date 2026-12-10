#!/usr/bin/env python3
"""Draws the tutorial's figures.

Usage: tools/figures.py docs/figures

Each figure is an SVG with a light and a dark theme (prefers-color-scheme),
in a monospace font. To change a figure, change its function here and run
this again; the SVG files are not edited by hand.
"""
import sys
from pathlib import Path
from html import escape

OUT = Path(sys.argv[1])
FONT = "ui-monospace, SFMono-Regular, Menlo, Consolas, 'DejaVu Sans Mono', monospace"
CW = 0.62  # width of one character, in em, with room to spare

STYLE = """
<style>
  text { font-family: %s; fill: #1f2328; }
  .muted { fill: #59636e; }
  .small { font-size: 11.5px; }
  .chip { fill: #f6f8fa; stroke: #afb8c1; stroke-width: 1.2; }
  .pi   { fill: #ddf4ff; stroke: #0969da; stroke-width: 1.4; }
  .head { fill: #fff1e5; stroke: #bc4c00; stroke-width: 2.2; }
  .stop { fill: #dafbe1; stroke: #1a7f37; stroke-width: 2.2; }
  .arg1 { fill: #ddf4ff; stroke: #0969da; stroke-width: 1.2; }
  .arg2 { fill: #fbefff; stroke: #8250df; stroke-width: 1.2; stroke-dasharray: 4 3; }
  .res  { fill: #dafbe1; stroke: #1a7f37; stroke-width: 1.4; }
  .t-blue { fill: #0969da; } .t-green { fill: #1a7f37; }
  .t-orange { fill: #bc4c00; } .t-purple { fill: #8250df; }
  .line { stroke: #59636e; stroke-width: 1.4; fill: none; }
  .ok   { stroke: #1a7f37; stroke-width: 1.6; fill: none; }
  .arc  { stroke: #bc4c00; stroke-width: 1.6; fill: none; }
  .badge { fill: #59636e; }
  .badge-t { fill: #ffffff; font-size: 11px; font-weight: bold; }
  .m-line { fill: #59636e; } .m-ok { fill: #1a7f37; } .m-arc { fill: #bc4c00; }
  .rule { stroke: #d0d7de; stroke-width: 1; }
  .fvar { fill: #fbefff; stroke: #8250df; stroke-width: 1.6; }
  .bindA { fill: #fff1e5; stroke: #bc4c00; stroke-width: 1.6; }
  .bindB { fill: #fbefff; stroke: #8250df; stroke-width: 1.6; }
  .new  { fill: #fff1e5; stroke: #bc4c00; stroke-width: 1.6; }
  .same { fill: none; stroke: #8c959f; stroke-width: 1.2; stroke-dasharray: 4 3; }
  .t-red { fill: #cf222e; }
  .bad  { stroke: #cf222e; stroke-width: 1.6; fill: none; }
  .m-bad { fill: #cf222e; }
  .edge { stroke: #8c959f; stroke-width: 1.2; fill: none; }
  .arcB { stroke: #8250df; stroke-width: 1.6; fill: none; }
  .m-arcB { fill: #8250df; }
  .box  { fill: none; stroke: #8c959f; stroke-width: 1.2; }
  .badc { fill: #ffebe9; stroke: #cf222e; stroke-width: 1.6; }
  .t-grey { fill: #a0a8b1; }
  @media (prefers-color-scheme: dark) {
    text { fill: #e6edf3; }
    .muted { fill: #9198a1; }
    .chip { fill: #161b22; stroke: #545d68; }
    .pi   { fill: #0c2d6b; stroke: #4493f8; }
    .head { fill: #3d1d00; stroke: #f0883e; }
    .stop { fill: #04260f; stroke: #3fb950; }
    .arg1 { fill: #0c2d6b; stroke: #4493f8; }
    .arg2 { fill: #2b1a4a; stroke: #ab7df8; }
    .res  { fill: #04260f; stroke: #3fb950; }
    .t-blue { fill: #4493f8; } .t-green { fill: #3fb950; }
    .t-orange { fill: #f0883e; } .t-purple { fill: #ab7df8; }
    .line { stroke: #9198a1; } .ok { stroke: #3fb950; } .arc { stroke: #f0883e; }
    .badge { fill: #9198a1; } .badge-t { fill: #0d1117; }
    .m-line { fill: #9198a1; } .m-ok { fill: #3fb950; } .m-arc { fill: #f0883e; }
    .rule { stroke: #3d444d; }
    .fvar { fill: #2b1a4a; stroke: #ab7df8; }
    .bindA { fill: #3d1d00; stroke: #f0883e; }
    .bindB { fill: #2b1a4a; stroke: #ab7df8; }
    .new  { fill: #3d1d00; stroke: #f0883e; }
    .same { stroke: #6e7681; }
    .t-red { fill: #f85149; } .bad { stroke: #f85149; } .m-bad { fill: #f85149; }
    .edge { stroke: #6e7681; } .box { stroke: #6e7681; }
    .badc { fill: #3c0d10; stroke: #f85149; }
    .t-grey { fill: #5c636b; }
    .arcB { stroke: #ab7df8; } .m-arcB { fill: #ab7df8; }
  }
</style>
<defs>
  <marker id="a-line" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path class="m-line" d="M0,0 L10,5 L0,10 z"/></marker>
  <marker id="a-ok" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path class="m-ok" d="M0,0 L10,5 L0,10 z"/></marker>
  <marker id="a-bad" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path class="m-bad" d="M0,0 L10,5 L0,10 z"/></marker>
  <marker id="a-arcB" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path class="m-arcB" d="M0,0 L10,5 L0,10 z"/></marker>
  <marker id="a-arc" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path class="m-arc" d="M0,0 L10,5 L0,10 z"/></marker>
</defs>
""" % FONT


class Svg:
    def __init__(self, w, h, title, desc):
        self.w, self.h, self.title, self.desc = w, h, title, desc
        self.parts = []

    def add(self, s):
        self.parts.append(s)

    def text(self, x, y, s, size=13, cls="", anchor="start", weight=None):
        c = f' class="{cls}"' if cls else ""
        a = f' text-anchor="{anchor}"' if anchor != "start" else ""
        wt = f' font-weight="{weight}"' if weight else ""
        sp = ' xml:space="preserve"' if "  " in s or s.startswith(" ") else ""
        self.add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}"{a}{c}{wt}{sp}>{escape(s)}</text>')

    def chip(self, cx, y, lines, size=13, cls="chip", tcls="", w=None):
        """A box centred at cx, top y; returns (left, right, top, bottom)."""
        n = max(len(l) for l in lines)
        w = w or n * CW * size + 16
        h = len(lines) * size * 1.35 + 10
        x = cx - w / 2
        self.add(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="5" class="{cls}"/>')
        for i, l in enumerate(lines):
            self.text(cx, y + 5 + size * 1.05 + i * size * 1.35, l, size, tcls, "middle")
        return x, x + w, y, y + h

    def arrow(self, pts, cls="line", marker="a-line", dash=False):
        d = "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts)
        da = ' stroke-dasharray="4 3"' if dash else ""
        self.add(f'<path d="{d}" class="{cls}" marker-end="url(#{marker})"{da}/>')

    def badge(self, cx, cy, n):
        self.add(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="9" class="badge"/>')
        self.text(cx, cy + 4, str(n), 11, "badge-t", "middle")

    def save(self, name):
        body = "\n".join(self.parts)
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w} {self.h}" '
               f'width="{self.w}" height="{self.h}" role="img" aria-labelledby="t d">\n'
               f'<!-- Generated by tools/figures.py; edit that, not this file. -->\n'
               f'<title id="t">{escape(self.title)}</title>\n<desc id="d">{escape(self.desc)}</desc>\n'
               f'{STYLE}\n{body}\n</svg>\n')
        (OUT / name).write_text(svg)


# --- infer: one panel per application ---------------------------------------
def infer_panel(s, top, title, head, segs, args, result, notes, only=False,
                head_label="infer", check="≡ ✓", result_label=None):
    """head: text; segs: list of (lines) for the Pi's domains then its codomain;
    args: list of (arg lines, type lines, infer label); result: lines;
    notes: {column: note under the check}."""
    s.text(16, top + 14, title[0], 13, weight="bold")
    if len(title) > 1:
        s.text(16, top + 31, title[1], 11.5, "muted")
    y_term = top + 44
    y_type = y_term + 70
    y_pi = y_term + 86 if only else y_type + 74
    gap = 22
    # column widths
    widths = []
    for i, seg in enumerate(segs):
        cands = [max(len(l) for l in seg)]
        if i < len(args):
            cands += [max(len(l) for l in args[i][0]), max((len(l) for l in args[i][1]), default=0)]
        else:
            cands += [max(len(l) for l in result)]
        widths.append(max(cands) * CW * 13 + 16)
    head_w = len(head) * CW * 13 + 16
    x = 16
    head_cx = x + head_w / 2
    x += head_w + 22
    cxs = []
    for w in widths:
        cxs.append(x + w / 2)
        x += w + gap
    # term row: head and arguments, as written
    hx0, hx1, hy0, hy1 = s.chip(head_cx, y_term, [head], cls="head")
    # head: infer gives the Pi (an L-shaped arrow down to the Pi row)
    pi_rects = []
    for i, seg in enumerate(segs):
        pi_rects.append(s.chip(cxs[i], y_pi, seg, cls="pi", w=widths[i] if False else None))
        if i + 1 < len(segs):
            mid = (cxs[i] + cxs[i + 1]) / 2
            s.text(mid, y_pi + 18, "→", 13, "t-blue", "middle")
    pi_mid = max(r[3] for r in pi_rects[:1]) - 14
    s.arrow([(head_cx, hy1), (head_cx, (pi_rects[0][2] + pi_rects[0][3]) / 2),
             (pi_rects[0][0] - 3, (pi_rects[0][2] + pi_rects[0][3]) / 2)])
    s.badge(head_cx - 14, (hy1 + y_pi) / 2 + 16, 1)
    s.text(head_cx + 6, (hy1 + y_pi) / 2 + 20, head_label, 11.5, "muted")
    # arguments: infer, then the check against the Pi's domain
    for i, (a, t, lab) in enumerate(args):
        ax0, ax1, ay0, ay1 = s.chip(cxs[i], y_term, a, cls="chip")
        if only:  # put in as it is: no infer, no check
            s.arrow([(cxs[i], ay1), (cxs[i], pi_rects[i][2] - 2)], dash=True)
            s.text(cxs[i] + 6, (ay1 + pi_rects[i][2]) / 2 + 4, lab, 11.5, "muted")
            continue
        tx0, tx1, ty0, ty1 = s.chip(cxs[i], y_type, t, cls="chip")
        s.arrow([(cxs[i], ay1), (cxs[i], ty0 - 2)])
        s.badge(cxs[i] - 14, (ay1 + ty0) / 2, i + 2)
        s.text(cxs[i] + 6, (ay1 + ty0) / 2 + 4, lab, 11.5, "muted")
        py0 = pi_rects[i][2]
        s.add(f'<line x1="{cxs[i]:.1f}" y1="{ty1:.1f}" x2="{cxs[i]:.1f}" y2="{py0:.1f}" class="ok" stroke-dasharray="3 3"/>')
        s.text(cxs[i] + 7, (ty1 + py0) / 2 + 5, check, 12 if len(check) > 3 else 13, "t-green", weight="bold")
        if i in notes:
            s.text(cxs[i] + 7, (ty1 + py0) / 2 + 19, notes[i], 11.5, "muted")
    # result: the codomain with the arguments put in
    k = len(args)
    r = pi_rects[k]
    y_res = r[3] + 40
    rx0, rx1, ry0, ry1 = s.chip(cxs[k], y_res, result, cls="res")
    s.arrow([(cxs[k], r[3]), (cxs[k], ry0 - 2)], cls="ok", marker="a-ok")
    s.badge(cxs[k] - 14, (r[3] + ry0) / 2, 2 if only else k + 2)
    if result_label:
        s.text(cxs[k] + 7, (r[3] + ry0) / 2 + 4, result_label, 11.5, "muted")
    s.right = max(getattr(s, "right", 0), rx1, r[1])
    return ry1, cxs


def fig_infer():
    s = Svg(490, 640, "infer, step by step",
            "To check theorem t : L = [1, 1, 2, 2] := rfl, the kernel first computes "
            "the type of the proof @rfl (List Nat) L, then compares it with the "
            "stated type by def eq. infer of @rfl (List Nat) L: infer the function, get a Pi; infer each "
            "argument and check its type against the Pi's domain; the result is "
            "the Pi's codomain with the arguments put in. infer(L) does the same, "
            "one level down.")
    # the goal: what this infer is for
    s.add('<rect x="16" y="8" width="452" height="70" rx="6" class="chip"/>')
    s.text(28, 30, "theorem t : L = [1, 1, 2, 2] := rfl", 13, weight="bold")
    s.text(28, 50, "Goal: compute the type of the proof, @rfl (List Nat) L.", 12)
    s.text(28, 67, "Then def eq compares it with L = [1, 1, 2, 2].", 12, "muted")
    bottom, cxs = infer_panel(
        s, 90, ["infer( @rfl (List Nat) L ) = ?"],
        "rfl", [["{α : Type}"], ["{a : α}"], ["a = a"]],
        [(["List Nat"], ["Type"], "infer"),
         (["L"], ["List Nat"], "infer (below)")],
        ["L = L"], {1: "(α is List Nat)"})
    s.text(cxs[2] + 36, bottom - 16, "α, a put in:", 11.5, "muted")
    s.text(cxs[2] + 36, bottom - 2, "the answer", 12, "t-green", weight="bold")
    s.add(f'<line x1="16" y1="{bottom + 22}" x2="{s.w - 16}" y2="{bottom + 22}" class="rule"/>')
    top = bottom + 30
    bottom2, cxs2 = infer_panel(
        s, top, ["↓ infer(L), one level down",
                 "L = twice (List.cons 1) (twice (List.cons 2) [])"],
        "twice",
        [["(f : List Nat", "→ List Nat)"], ["(x : List Nat)"], ["List Nat"]],
        [(["List.cons 1"], ["List Nat", "→ List Nat"], "infer"),
         (["twice", "(List.cons 2) []"], ["List Nat"], "infer again")],
        ["List Nat"], {})
    s.text(cxs2[2] - 50, bottom2 - 8, "so L : List Nat", 11.5, "muted", "end")
    s.h = bottom2 + 12
    s.w = int(s.right + 16)
    s.save("infer.svg")


# --- whnf: the head changes, the arguments ride along ------------------------
def spine(s, y, x, parts, size=13):
    """parts: list of (lines or rich, cls); returns list of rects."""
    rects = []
    for lines, cls in parts:
        n = max(len(l) for l in lines) if isinstance(lines[0], str) else sum(len(t) for t, _ in lines)
        w = n * CW * size + 16
        if isinstance(lines[0], str):
            r = s.chip(x + w / 2, y, lines, size, cls)
        else:  # rich: list of (text, text class), one line
            h = size * 1.35 + 10
            s.add(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="5" class="{cls}"/>')
            tx = x + 8
            for t, tc in lines:
                s.text(tx, y + 5 + size * 1.05, t, size, tc)
                tx += len(t) * CW * size
            r = (x, x + w, y, y + h)
        rects.append(r)
        x = r[1] + 8
    return rects


def fig_whnf():
    s = Svg(470, 330, "whnf, step by step",
            "whnf of twice (List.cons 1) a2: delta unfolds the head twice, beta "
            "puts the arguments into the fun, and the head List.cons is a "
            "constructor, so it stops. The argument a2 is carried along and "
            "never looked at.")
    s.text(16, 20, "whnf( twice (List.cons 1) a₂ )", 13, weight="bold")
    s.text(16, 38, "a₂ = twice (List.cons 2) []", 11.5, "t-purple")
    x0 = 16
    y = 56
    r1 = spine(s, y, x0, [(["twice"], "head"), (["List.cons 1"], "arg1"), (["a₂"], "arg2")])
    s.text(r1[0][0] + 4, r1[0][3] + 15, "head: a definition", 11.5, "t-orange")
    y2 = y + 82
    s.arrow([(x0 + 140, r1[0][3] + 22), (x0 + 140, y2 - 4)])
    s.text(x0 + 150, (r1[0][3] + y2) / 2 + 8, "delta: unfold twice", 12)
    r2 = spine(s, y2, x0, [(["fun f x => f (f x)"], "head"), (["List.cons 1"], "arg1"), (["a₂"], "arg2")])
    s.text(r2[0][0] + 4, r2[0][3] + 15, "head: a fun", 11.5, "t-orange")
    y3 = y2 + 82
    s.arrow([(x0 + 140, r2[0][3] + 22), (x0 + 140, y3 - 4)])
    s.text(x0 + 150, (r2[0][3] + y3) / 2 + 2, "beta: put the arguments in", 12)
    s.add(f'<text x="{x0 + 150:.1f}" y="{(r2[0][3] + y3) / 2 + 17:.1f}" font-size="11.5" xml:space="preserve">'
          f'<tspan class="muted">f (f x) with f := </tspan><tspan class="t-blue">List.cons 1</tspan>'
          f'<tspan class="muted">, x := </tspan><tspan class="t-purple">a₂</tspan></text>')
    r3 = spine(s, y3, x0, [
        ([("List.cons", "t-blue")], "stop"),
        ([("1", "t-blue")], "chip"),
        ([("List.cons 1 ", "t-blue"), ("a₂", "t-purple")], "chip")])
    s.text(r3[0][0] + 4, r3[0][3] + 15, "head: a constructor. Stop.", 11.5, "t-green")
    yb = r3[0][3] + 44
    s.text(16, yb, "Only the head is computed. The arguments are moved", 12, "muted")
    s.text(16, yb + 17, "into place as they are; a₂ is never looked at.", 12, "muted")
    s.h = yb + 30
    s.save("whnf.svg")


# --- de Bruijn: a variable is a count of binders -----------------------------
def tokens(s, x, y, toks, size=15):
    """toks: list of (text, class). Returns list of (x0, x1) per token."""
    out = []
    cw = CW * size
    for t, cls in toks:
        if t == " ":
            x += cw * 0.6
            out.append((x, x))
            continue
        if t == ")":
            x -= cw * 0.6
        s.text(x, y, t, size, cls)
        out.append((x, x + len(t) * cw * 0.97))
        x += len(t) * cw + cw * 0.6
    return out


def arc(s, x_from, x_to, y, height, cls="arc", marker="a-arc"):
    mid = (x_from + x_to) / 2
    s.add(f'<path d="M{x_from:.1f},{y:.1f} C{x_from:.1f},{y - height:.1f} {x_to:.1f},{y - height:.1f} '
          f'{x_to:.1f},{y - 3:.1f}" class="{cls}" marker-end="url(#{marker})"/>')


def fig_debruijn():
    s = Svg(470, 400, "de Bruijn indices",
            "A bound variable is written as the number of binders between it and "
            "its own binder. In fun x => fun y => x, x crosses fun y, so it is #1; "
            "in fun x => fun y => y, it is #0. fun x => x and fun y => y both "
            "become fun => #0.")
    size = 15
    cw = CW * size
    rows = [
        ("x", [("fun", ""), ("x", "t-orange"), ("=>", "muted"), ("fun", ""), ("y", ""), ("=>", "muted"), ("x", "t-orange")],
         [("fun", "t-orange"), ("=>", "muted"), ("fun", ""), ("=>", "muted"), ("#1", "t-orange")],
         1, 6, 0, 4, ["x is bound by the outer fun:", "count binders outwards: fun y is 0, fun x is 1 ⇒ #1"]),
        ("y", [("fun", ""), ("x", ""), ("=>", "muted"), ("fun", ""), ("y", "t-orange"), ("=>", "muted"), ("y", "t-orange")],
         [("fun", ""), ("=>", "muted"), ("fun", "t-orange"), ("=>", "muted"), ("#0", "t-orange")],
         4, 6, 2, 4, ["y is bound by the nearest fun:", "the first binder outwards is 0 ⇒ #0"]),
    ]
    y = 20
    s.text(16, y, "Names", 12, "muted")
    s.text(258, y, "What the kernel stores", 12, "muted")
    y += 46
    for _, named, nameless, b_named, v_named, b_nl, v_nl, caption in rows:
        n = tokens(s, 16, y, named, size)
        bx = (n[b_named][0] + n[b_named][1]) / 2
        vx = (n[v_named][0] + n[v_named][1]) / 2
        arc(s, vx, bx, y - 15, 30)
        s.text(226, y, "⇒", size, "muted", "middle")
        m = tokens(s, 258, y, nameless, size)
        bx2 = (m[b_nl][0] + m[b_nl][1]) / 2
        vx2 = (m[v_nl][0] + m[v_nl][1]) / 2
        arc(s, vx2, bx2, y - 15, 30)
        # count the binders, going outwards from the variable
        funs = [i for i, (t, _) in enumerate(nameless) if t == "fun"]
        k = 0
        for i in reversed(funs):
            if i < b_nl:
                break
            cx = (m[i][0] + m[i][1]) / 2
            s.add(f'<circle cx="{cx:.1f}" cy="{y + 14:.1f}" r="8" class="badge"/>')
            s.text(cx, y + 18, str(k), 11, "badge-t", "middle")
            k += 1
        s.text(16, y + 40, caption[0], 12, "muted")
        s.text(16, y + 56, caption[1], 12, "muted")
        y += 116
    # same text: alpha-equivalent terms
    s.add(f'<line x1="16" y1="{y - 34}" x2="454" y2="{y - 34}" class="rule"/>')
    for named in ([("fun", ""), ("x", "t-orange"), ("=>", "muted"), ("x", "t-orange")],
                  [("fun", ""), ("y", "t-orange"), ("=>", "muted"), ("y", "t-orange")]):
        n = tokens(s, 16, y, named, size)
        arc(s, (n[3][0] + n[3][1]) / 2, (n[1][0] + n[1][1]) / 2, y - 15, 22)
        s.text(226, y, "⇒", size, "muted", "middle")
        m = tokens(s, 258, y, [("fun", "t-orange"), ("=>", "muted"), ("#0", "t-orange")], size)
        arc(s, (m[2][0] + m[2][1]) / 2, (m[0][0] + m[0][1]) / 2, y - 15, 22)
        y += 50
    s.text(16, y - 8, "Different names, the same numbers: equal terms are equal text.", 12, "muted")
    s.h = y + 8
    s.save("debruijn.svg")


def fig_infer_only():
    s = Svg(490, 300, "infer_only",
            "infer_only of @rfl (List Nat) L: the arguments are put into the "
            "Pi as they are, without being inferred or checked, and the result "
            "is L = L. L is never looked at.")
    bottom, cxs = infer_panel(
        s, 8, ["infer_only( @rfl (List Nat) L ) = ?"],
        "rfl", [["{α : Type}"], ["{a : α}"], ["a = a"]],
        [(["List Nat"], [], "put in"), (["L"], [], "put in")],
        ["L = L"], {}, only=True)
    s.text(cxs[2] + 36, bottom - 16, "α, a put in:", 11.5, "muted")
    s.text(cxs[2] + 36, bottom - 2, "the answer", 12, "t-green", weight="bold")
    s.text(16, bottom - 16, "No infer of List Nat or L,", 12, "muted")
    s.text(16, bottom - 1, "no ✓: L is never looked at.", 12, "muted")
    s.h = bottom + 12
    s.w = int(s.right + 130)
    s.save("infer-only.svg")


def pairs(s, y_top, y_bot, x, top, bot, verdicts, size=13, minw=0):
    """Two spines, one above the other, argument by argument; a line joins
    each pair with its verdict. Returns the bottom rects."""
    xs = []
    for (t, tc), (b, bc) in zip(top, bot):
        w = max(max(len(t), len(b)) * CW * size + 16, minw)
        xs.append((x, w))
        x += w + 10
    for (x0, w), (t, tc), (b, bc), v in zip(xs, top, bot, verdicts):
        s.chip(x0 + w / 2, y_top, [t], size, tc, w=w)
        r = s.chip(x0 + w / 2, y_bot, [b], size, bc, w=w)
        cx = x0 + w / 2
        h = size * 1.35 + 10
        ok = v.startswith("≡")
        s.add(f'<line x1="{cx:.1f}" y1="{y_top + h:.1f}" x2="{cx:.1f}" y2="{y_bot:.1f}" '
              f'class="{"ok" if ok else "line"}" stroke-dasharray="3 3"/>')
        s.text(cx + 5, (y_top + h + y_bot) / 2 + 5, "≡ ✓" if v == "≡" else v, 12,
               "t-green" if ok else "t-orange", weight="bold")
    return xs


def fig_defeq():
    s = Svg(470, 420, "def eq, step by step",
            "def eq of L = L against L = [1, 1, 2, 2]: compare the heads, then the "
            "arguments pair by pair. L against [1, 1, 2, 2] differ as written, so "
            "whnf computes the head of L, List.cons, and the comparison goes on "
            "into the arguments.")
    s.text(16, 20, "L = L ≡? L = [1, 1, 2, 2]", 13, weight="bold")
    s.text(16, 44, "Both are Eq applied to three arguments:", 12)
    xs = pairs(s, 56, 118, 16,
               [("Eq", "head"), ("List Nat", "chip"), ("L", "chip"), ("L", "chip")],
               [("Eq", "head"), ("List Nat", "chip"), ("L", "chip"), ("[1, 1, 2, 2]", "chip")],
               ["≡", "≡", "≡", "differ"])
    x_end = xs[3][0] + xs[3][1] + 10
    s.text(x_end, 76, "L = L,", 11.5, "muted")
    s.text(x_end, 90, "found by infer", 11.5, "muted")
    s.text(x_end, 138, "L = [1, 1, 2, 2],", 11.5, "muted")
    s.text(x_end, 152, "the theorem's type", 11.5, "muted")
    # the last pair, computed
    x_last = xs[3][0] + xs[3][1] / 2
    y = 176
    s.arrow([(x_last, 150), (x_last, y + 10)], marker="a-line")
    s.text(x_last + 8, y - 4, "compute the heads, compare again", 12)
    y += 26
    s.text(16, y + 8, "L, at its head, against [1, 1, 2, 2]:", 12)
    xs2 = pairs(s, y + 20, y + 82, 16,
                [("List.cons", "stop"), ("1", "chip"), ("List.cons 1 a₂", "chip")],
                [("List.cons", "stop"), ("1", "chip"), ("[1, 2, 2]", "chip")],
                ["≡", "≡", "differ"])
    x3 = xs2[2][0] + xs2[2][1] / 2
    s.arrow([(x3, y + 114), (x3, y + 140)])
    s.text(x3 + 8, y + 134, "the same again, one level down", 12)
    s.text(16, y + 168, "a₂ = twice (List.cons 2) [] is computed only when", 12, "muted")
    s.text(16, y + 185, "the comparison reaches it. Every pair ends ≡ ✓: equal.", 12, "muted")
    s.h = y + 198
    s.save("defeq.svg")


# --- trees -------------------------------------------------------------------
class N:
    """A node of a drawn tree: a chip, a note under it, children below."""
    def __init__(self, label, *kids, cls="chip", tcls="", note="", ncls="muted"):
        self.label, self.kids, self.cls, self.tcls = label, list(kids), cls, tcls
        self.note, self.ncls = note, ncls


def tree_measure(n, size=13, gap=12):
    n.cw = len(n.label) * CW * size + 16
    own = max(n.cw, len(n.note) * CW * 11.5 + 4 if n.note else 0)
    for k in n.kids:
        tree_measure(k, size, gap)
    kids = sum(k.w for k in n.kids) + gap * max(0, len(n.kids) - 1)
    n.w = max(own, kids)


def tree_draw(s, n, x, y, dy=54, size=13, gap=12):
    """Draws n with its left edge at x and its top at y; returns its centre."""
    kids_w = sum(k.w for k in n.kids) + gap * max(0, len(n.kids) - 1)
    kx = x + (n.w - kids_w) / 2
    centres = []
    for k in n.kids:
        centres.append(tree_draw(s, k, kx, y + dy, dy, size, gap))
        kx += k.w + gap
    cx = (centres[0] + centres[-1]) / 2 if centres else x + n.w / 2
    h = size * 1.35 + 10
    for kc in centres:
        s.add(f'<line x1="{cx:.1f}" y1="{y + h:.1f}" x2="{kc:.1f}" y2="{y + dy:.1f}" class="edge"/>')
    s.chip(cx, y, [n.label], size, n.cls, n.tcls, w=n.cw)
    if n.note:
        s.text(cx, y + h + 14, n.note, 11.5, n.ncls, "middle")
    n.cx, n.y = cx, y
    return cx


def tree(s, n, x, y, dy=54):
    tree_measure(n)
    tree_draw(s, n, x, y, dy)
    return n


def depth(n):
    return 1 + max((depth(k) for k in n.kids), default=0)


# --- section 2 ----------------------------------------------------------------
def fig_capture():
    s = Svg(470, 270, "Capture",
            "Putting y in for x in fun x => fun y => x, naively, gives fun y => y: "
            "the outer y is captured by the inner binder, and the function is now "
            "the identity. Renaming the inner binder first gives the right answer, "
            "fun z => y.")
    size = 15
    s.text(16, 18, "Apply fun x => fun y => x to a variable y:", 12, "muted")
    y = 64
    n = tokens(s, 16, y, [("(fun", ""), ("x", "t-orange"), ("=>", "muted"), ("fun", ""),
                          ("y", ""), ("=>", "muted"), ("x", "t-orange"), (")", ""),
                          ("y", "t-purple")], size)
    arc(s, (n[6][0] + n[6][1]) / 2, (n[1][0] + n[1][1]) / 2, y - 15, 26)
    s.text(n[8][1] + 10, y - 6, "← a variable y", 11.5, "t-purple")
    s.text(n[8][1] + 10, y + 8, "from outside", 11.5, "t-purple")
    s.arrow([(40, y + 12), (40, y + 50)])
    s.text(50, y + 36, "put y in for x, as written", 12)
    y2 = y + 96
    m = tokens(s, 16, y2, [("fun", ""), ("y", "t-red"), ("=>", "muted"), ("y", "t-purple")], size)
    s.add(f'<path d="M{(m[3][0] + m[3][1]) / 2:.1f},{y2 - 15:.1f} C{(m[3][0] + m[3][1]) / 2:.1f},{y2 - 40:.1f} '
          f'{(m[1][0] + m[1][1]) / 2:.1f},{y2 - 40:.1f} {(m[1][0] + m[1][1]) / 2:.1f},{y2 - 18:.1f}" '
          f'class="bad" marker-end="url(#a-bad)"/>')
    s.text(m[3][1] + 24, y2 - 6, "✗ captured: the outer y now", 12, "t-red")
    s.text(m[3][1] + 24, y2 + 10, "points at the inner binder", 12, "t-red")
    s.text(16, y2 + 34, "That is the identity: a different function.", 12, "muted")
    y3 = y2 + 80
    k = tokens(s, 16, y3, [("fun", ""), ("z", ""), ("=>", "muted"), ("y", "t-purple")], size)
    s.text(k[3][1] + 24, y3 - 6, "✓ rename the inner binder first:", 12, "t-green")
    s.text(k[3][1] + 24, y3 + 10, "y stays the outer y", 12, "t-green")
    s.h = y3 + 24
    s.save("capture.svg")


def fig_node_table():
    s = Svg(470, 470, "Nodes in a table",
            "The value of two, Nat.succ (Nat.succ Nat.zero), as nodes in a table. "
            "Each App names its function and argument by index; both point at "
            "node 11, which is stored once. Read as a tree, node 11 appears twice.")
    rows = [("1", "Const Nat"), ("6", "Const Nat.zero"), ("11", "Const Nat.succ"),
            ("36", "App fn 11, arg 6"), ("37", "App fn 11, arg 36")]
    x0, iw, nw, rh, y0 = 132, 40, 170, 32, 44
    s.text(x0, y0 - 10, "index", 11.5, "muted")
    s.text(x0 + iw + 8, y0 - 10, "node", 11.5, "muted")
    cy = {}
    for i, (ix, node) in enumerate(rows):
        y = y0 + i * rh
        cls = "new" if ix == "11" else "chip"
        s.add(f'<rect x="{x0}" y="{y}" width="{iw}" height="{rh}" class="chip"/>')
        s.add(f'<rect x="{x0 + iw}" y="{y}" width="{nw}" height="{rh}" class="{cls}"/>')
        s.text(x0 + iw / 2, y + 21, ix, 13, "", "middle")
        s.text(x0 + iw + 8, y + 21, node, 13)
        cy[ix] = y + rh / 2
    right = x0 + iw + nw
    # fn arrows solid, arg arrows dashed
    # (from, to, how far out, arg?, leaves at, arrives at)
    for (src, dst, off, dash, dy0, dy1) in [("37", "36", 20, True, 7, 6), ("36", "11", 20, False, -7, -6),
                                            ("36", "6", 40, True, 7, 0), ("37", "11", 60, False, -7, 6)]:
        xa = right + off
        s.arrow([(right, cy[src] + dy0), (xa, cy[src] + dy0), (xa, cy[dst] + dy1),
                 (right + 2, cy[dst] + dy1)], dash=dash)
    s.text(right + 72, cy["6"] + 4, "─ fn", 11.5, "muted")
    s.text(right + 72, cy["6"] + 20, "┄ arg", 11.5, "muted")
    s.arrow([(x0 - 90, cy["37"]), (x0 - 4, cy["37"])])
    s.text(16, cy["37"] - 6, "value of two", 11.5, "muted")
    s.arrow([(x0 - 90, cy["1"]), (x0 - 4, cy["1"])])
    s.text(16, cy["1"] - 6, "type of two", 11.5, "muted")
    yt = y0 + len(rows) * rh + 40
    s.text(16, yt, "Read as a tree, node 11 shows up twice;", 12, "muted")
    s.text(16, yt + 16, "the table holds it once, and both Apps point at it.", 12, "muted")
    t = N("37 App", N("11 Nat.succ", cls="new"),
          N("36 App", N("11 Nat.succ", cls="new"), N("6 Nat.zero")))
    tree(s, t, 60, yt + 34)
    s.h = yt + 34 + 3 * 54 - 10
    s.save("node-table.svg")


# --- section 3 ----------------------------------------------------------------
def fig_infer_const():
    s = Svg(470, 360, "infer of a constant",
            "infer of id.{1}: find the declaration of id, take its type, and "
            "put the level 1 in for the universe parameter u.")
    s.text(16, 20, "infer( id.{1} ) = ?", 13, weight="bold")
    hx0, hx1, hy0, hy1 = s.chip(60, 36, ["id.{1}"], cls="head")
    s.text(hx1 + 10, 54, "a constant: a name, and a level for each", 11.5, "muted")
    s.text(hx1 + 10, 68, "universe parameter", 11.5, "muted")
    by = 116
    s.arrow([(60, hy1), (60, by - 2)])
    s.badge(46, (hy1 + by) / 2, 1)
    s.text(70, (hy1 + by) / 2 + 4, "find_decl(id): look it up", 11.5, "muted")
    s.add(f'<rect x="16" y="{by}" width="438" height="92" rx="6" class="box"/>')
    s.text(28, by + 20, "Decl id", 13, weight="bold")
    for i, (k, v, c) in enumerate([("lparams", "[u]", ""), ("type", "{α : Sort u} → α → α", "t-blue"),
                                   ("value", "fun {α} => fun a => a", "muted")]):
        s.text(28, by + 42 + 20 * i, k, 13, "muted")
        s.text(104, by + 42 + 20 * i, v, 13, c)
    ry = by + 92 + 62
    s.arrow([(60, by + 92), (60, ry - 2)])
    s.badge(46, by + 92 + 31, 2)
    s.text(70, by + 92 + 26, "instantiate_lparams: u := 1", 11.5)
    s.text(70, by + 92 + 41, "lparams [u] and levels [1], matched by position", 11.5, "muted")
    rx0, rx1, ry0, ry1 = s.chip(16 + 110, ry, ["{α : Sort 1} → α → α"], cls="res")
    s.text(rx1 + 10, ry + 21, "= {α : Type} → α → α", 12, "muted")
    s.h = ry1 + 14
    s.save("infer-const.svg")


def fig_lparams():
    s = Svg(470, 560, "instantiate_lparams keeps what does not change",
            "List.length's type before and after u := 0. Nodes with a u in them, "
            "and every node above them, are made new; #0 and Nat hold no level, "
            "so the new tree points at the same nodes.")
    s.text(16, 20, "@List.length.{u}, before", 13, weight="bold")
    before = N("Pi {α}", N("Sort (u+1)", tcls="t-orange"),
               N("Pi", N("App", N("List.{u}", tcls="t-orange"), N("#0")), N("Nat")))
    tree(s, before, 60, 36)
    y = 36 + 4 * 54 - 10
    s.arrow([(40, y), (40, y + 38)])
    s.text(52, y + 24, "instantiate_lparams: u := 0", 12)
    y2 = y + 56
    s.text(16, y2, "after", 13, weight="bold")
    after = N("Pi {α}", N("Sort 1", cls="new"),
              N("Pi", N("App", N("List.{0}", cls="new"), N("#0", cls="same", note="same")),
                N("Nat", cls="same", note="same"), cls="new"), cls="new")
    after.kids[1].kids[0].cls = "new"
    tree(s, after, 60, y2 + 16)
    yl = y2 + 16 + 4 * 54 + 22
    s.add(f'<rect x="16" y="{yl - 11}" width="22" height="14" rx="3" class="new"/>')
    s.text(46, yl, "a new node", 11.5, "muted")
    s.add(f'<rect x="150" y="{yl - 11}" width="22" height="14" rx="3" class="same"/>')
    s.text(180, yl, "the same node as before: no level in it", 11.5, "muted")
    s.h = yl + 12
    s.save("lparams.svg")


# --- section 4 ----------------------------------------------------------------
def scope_line(s, x, y, parts, size=13):
    """One line of text with chips in it: parts are (text, text class) or
    (text, chip class, True). Returns the rect of each chip."""
    cw = CW * size
    rects = []
    for part in parts:
        if len(part) == 3:
            t, cls, _ = part
            w = len(t) * cw + 14
            rects.append(s.chip(x + w / 2, y - size - 4, [t], size, cls, w=w))
            x += w + 4
        else:
            t, tc = part
            s.add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" xml:space="preserve"'
                  f'{" class=" + chr(34) + tc + chr(34) if tc else ""}>{escape(t)}</text>')
            x += len(t) * cw
    return rects


def lam_pi_panel(s, y0, title, outer, inner_head, inner_tail, body, notes, foot):
    s.text(16, y0, title, 13, weight="bold")
    # α's scope: everything after its binder
    scope_line(s, 16, y0 + 26, outer)
    s.add(f'<rect x="16" y="{y0 + 36}" width="438" height="118" rx="8" class="bindA" fill-opacity="0.35"/>')
    s.text(446, y0 + 52, "α's scope", 11, "t-orange", "end")
    # inside it: a's binder, whose type is still only in α's scope
    scope_line(s, 32, y0 + 66, inner_head + [("#0", "bindA", True)] + inner_tail)
    # a's scope: the body
    s.add(f'<rect x="32" y="{y0 + 80}" width="406" height="62" rx="8" class="bindB" fill-opacity="0.5"/>')
    s.text(430, y0 + 96, "a's scope", 11, "t-purple", "end")
    cls = "bindB" if body == "#0" else "bindA"
    scope_line(s, 48, y0 + 120, [(body, cls, True)])
    s.text(100, y0 + 102, notes[0], 11.5, "muted")
    s.text(100, y0 + 118, notes[1], 11.5, "muted")
    s.text(16, y0 + 174, foot, 11.5, "muted")


def fig_lam_pi():
    s = Svg(470, 450, "Lam and Pi: scopes",
            "id's value and type, with each binder's scope drawn as a box. The "
            "type of a, #0, is inside α's box but not inside a's, so it is α. The "
            "body is inside both: in the value it is #0, a; in the type, #1, α.")
    lam_pi_panel(s, 20, "value: fun {α : Sort u} => fun (a : α) => a",
                 [("fun {", ""), ("α", "t-orange"), (" : Sort u} =>", "")],
                 [("fun (", ""), ("a", "t-purple"), (" : ", "")], [(") =>", "")],
                 "#0", ["the body, a: the nearest box is a's,",
                        "so a is 0 boxes out: #0"],
                 "a's type (#0 above) is outside a's box: 0 boxes out is α.")
    lam_pi_panel(s, 236, "type: {α : Sort u} → (a : α) → α",
                 [("{", ""), ("α", "t-orange"), (" : Sort u} →", "")],
                 [("(", ""), ("a", "t-purple"), (" : ", "")], [(") →", "")],
                 "#1", ["the result, α: out of a's box (0),",
                        "then α's (1): #1"],
                 "A bvar counts the boxes around it, from the inside out.")
    s.h = 236 + 190
    s.save("lam-pi.svg")


def fig_open_close():
    s = Svg(470, 520, "Going under a binder",
            "fun (a : Nat) => Nat.succ #0. instantiate puts a free variable a in for "
            "#0 and push_local records a : Nat in the local context; the body can "
            "then be inferred on its own. abstract turns a back into #0.")
    s.text(16, 20, "fun (a : Nat) => Nat.succ #0", 13, weight="bold")
    t1 = N("Lam (a)", N("Nat"), N("App", N("Nat.succ"), N("#0", cls="bindB", note="bound by Lam (a)")),
           cls="bindB")
    tree(s, t1, 16, 36)
    y = 36 + 3 * 54 + 6
    s.arrow([(40, y), (40, y + 44)])
    s.badge(26, y + 22, 1)
    s.text(52, y + 17, "instantiate the body: #0 := FVar a", 12)
    s.text(52, y + 33, "push_local: a : Nat goes in the context", 12, "muted")
    y2 = y + 70
    s.text(16, y2, "the body, on its own", 13, weight="bold")
    t2 = N("App", N("Nat.succ"), N("a", cls="fvar", note="FVar: a name"))
    tree(s, t2, 16, y2 + 14)
    cx0 = 250
    s.add(f'<rect x="{cx0}" y="{y2 + 14}" width="204" height="62" rx="6" class="box"/>')
    s.text(cx0 + 12, y2 + 34, "local context", 11.5, "muted")
    s.text(cx0 + 12, y2 + 58, "a : Nat", 13, "t-purple")
    s.text(cx0, y2 + 96, "infer(a): look it up, Nat.", 11.5, "muted")
    s.text(cx0, y2 + 112, "No counting: a is a", 11.5, "muted")
    s.text(cx0, y2 + 127, "at every depth.", 11.5, "muted")
    y3 = y2 + 14 + 2 * 54 + 22
    s.arrow([(40, y3), (40, y3 + 44)])
    s.badge(26, y3 + 22, 2)
    s.text(52, y3 + 17, "abstract a: a := #0", 12)
    s.text(52, y3 + 33, "and a binder goes back around it", 12, "muted")
    y4 = y3 + 62
    t3 = N("Lam (a)", N("Nat"), N("App", N("Nat.succ"), N("#0", cls="bindB")), cls="bindB")
    tree(s, t3, 16, y4)
    s.h = y4 + 3 * 54 - 10
    s.save("open-close.svg")


# --- section 5 ----------------------------------------------------------------
def fig_infer_app():
    s = Svg(470, 320, "infer_app",
            "infer_app of @id.{1} Nat Nat.zero, with the code's names: infer the "
            "function, then for each argument infer it and compare with is_def_eq, "
            "then instantiate the result.")
    bottom, cxs = infer_panel(
        s, 8, ["infer_app( @id.{1} Nat Nat.zero ) = ?"],
        "id.{1}", [["{α : Type}"], ["(a : α)"], ["α"]],
        [(["Nat"], ["Type"], "infer(a)"), (["Nat.zero"], ["Nat"], "infer(a)")],
        ["Nat"], {1: "(α is Nat)"}, head_label="infer(f)", check="is_def_eq ✓",
        result_label="instantiate")
    s.h = bottom + 12
    s.w = int(s.right + 110)
    s.save("infer-app.svg")


# --- section 6 ----------------------------------------------------------------
def fig_ladder():
    s = Svg(470, 400, "The universe ladder",
            "Prop is Sort 0, Type is Sort 1, Type 1 is Sort 2. Each thing sits in "
            "the band of its type: Nat in Type, Prop in Type, Type in Type 1. "
            "Each band's own name sits in the band above.")
    bands = [("Sort 2", "= Type 1", ["Type", "Nat → Type"]),
             ("Sort 1", "= Type", ["Nat", "List Nat", "Prop", "Nat → Nat"]),
             ("Sort 0", "= Prop", ["1 = 1", "True"])]
    s.text(16, 20, "… and so on up: no top rung", 11.5, "muted")
    y = 32
    bh = 66
    where = {}
    for name, alias, items in bands:
        s.add(f'<rect x="16" y="{y}" width="438" height="{bh - 8}" rx="6" class="chip"/>')
        s.text(28, y + 24, name, 13, weight="bold")
        s.text(28, y + 42, alias, 12, "muted")
        where[name] = (28, y + 30)
        x = 250 if name == "Sort 0" else 120
        for it in items:
            w = len(it) * CW * 13 + 16
            cls = "pi" if it in ("Prop", "Type") else "chip"
            r = s.chip(x + w / 2, y + 14, [it], 13, cls, w=w)
            where[it] = r
            x += w + 10
        y += bh
    # the terms below the bands
    s.add(f'<rect x="16" y="{y}" width="438" height="{bh - 8}" rx="6" class="same"/>')
    s.text(28, y + 24, "terms", 13, weight="bold")
    s.text(28, y + 42, "not types", 12, "muted")
    for t, ty in [("5", "Nat"), ("rfl", "1 = 1")]:
        tr = where[ty]
        cx = (tr[0] + tr[1]) / 2
        r = s.chip(cx, y + 14, [t], 13, "chip")
        s.arrow([(cx, r[2]), (cx, tr[3] + 2)], cls="ok", marker="a-ok")
    s.text(330, y + 32, "↑ “has type”", 11.5, "t-green")
    s.text(16, y + bh + 14, "Blue: the name of the band below. Sort u : Sort (u+1),", 12, "muted")
    s.text(16, y + bh + 30, "so Prop lives in Type, and Type in Type 1.", 12, "muted")
    s.h = y + bh + 42
    s.save("ladder.svg")


def strike(s, r):
    s.add(f'<line x1="{r[0] + 4:.1f}" y1="{r[3] - 4:.1f}" x2="{r[1] - 4:.1f}" y2="{r[2] + 4:.1f}" class="bad"/>')


def fig_normalize():
    s = Svg(470, 420, "Normalizing a level",
            "max (max u v) (max (u+1) (v+1)): flatten the maxes into a list of "
            "terms, group them by base, keep the largest of each group: "
            "max (u+1) (v+1).")
    s.text(16, 20, "normalize( max (max u v) (max (u+1) (v+1)) )", 13, weight="bold")
    t = N("max", N("max", N("u"), N("v")), N("max", N("u+1"), N("v+1")))
    tree(s, t, 120, 36, dy=48)
    y = 36 + 3 * 48 + 4
    s.arrow([(40, y), (40, y + 34)])
    s.badge(26, y + 17, 1)
    s.text(52, y + 22, "flatten the maxes: a list of base + k", 12)
    y += 44
    xs = {}
    x = 120
    for lab in ["u", "u+1", "v", "v+1"]:
        w = len(lab) * CW * 13 + 16
        xs[lab] = s.chip(x + w / 2, y, [lab], 13, "chip", w=w)
        x += w + (30 if lab == "u+1" else 10)
    s.text(xs["u"][0], y + 44, "base u", 11.5, "muted")
    s.text(xs["v"][0], y + 44, "base v", 11.5, "muted")
    y += 56
    s.arrow([(40, y), (40, y + 34)])
    s.badge(26, y + 17, 2)
    s.text(52, y + 14, "same base: keep the largest k", 12)
    s.text(52, y + 30, "(u is covered by u+1, v by v+1)", 12, "muted")
    y += 44
    x = 120
    for lab in ["u", "u+1", "v", "v+1"]:
        w = len(lab) * CW * 13 + 16
        cls = "same" if lab in ("u", "v") else "res"
        r = s.chip(x + w / 2, y, [lab], 13, cls, w=w)
        if lab in ("u", "v"):
            strike(s, r)
        x += w + (30 if lab == "u+1" else 10)
    y += 44
    s.arrow([(40, y), (40, y + 30)])
    s.badge(26, y + 15, 3)
    s.text(52, y + 20, "the max of what is left", 12)
    y += 38
    s.chip(120 + 80, y, ["max (u+1) (v+1)"], 13, "res")
    s.text(16, y + 54, "Two levels are equal when their normal forms are the same.", 12, "muted")
    s.h = y + 66
    s.save("normalize.svg")


# --- section 7 ----------------------------------------------------------------
def fig_whnf_id():
    s = Svg(470, 470, "whnf of id twice, step by step",
            "whnf of @id _ twice (List.cons 1) []: delta unfolds id, beta takes "
            "two arguments, twice comes to the head and is unfolded in turn, "
            "beta again, and List.cons is a constructor: stop.")
    s.text(16, 20, "whnf( @id _ twice (List.cons 1) [] )", 13, weight="bold")
    x0 = 16
    rows = [
        ([(["id"], "head"), (["_"], "chip"), ([("twice", "t-purple")], "arg2"),
          (["List.cons 1"], "arg1"), (["[]"], "chip")],
         "head: a definition", "t-orange", "delta: unfold id"),
        ([(["fun {α} a => a"], "head"), (["_"], "chip"), ([("twice", "t-purple")], "arg2"),
          (["List.cons 1"], "arg1"), (["[]"], "chip")],
         "head: a fun", "t-orange", "beta: it takes _ and twice"),
        ([([("twice", "t-purple")], "head"), (["List.cons 1"], "arg1"), (["[]"], "chip")],
         "head: a definition, now", "t-orange", "delta: unfold twice"),
        ([(["fun f x => f (f x)"], "head"), (["List.cons 1"], "arg1"), (["[]"], "chip")],
         "head: a fun", "t-orange", "beta: f := List.cons 1, x := []"),
        ([([("List.cons", "t-blue")], "stop"), ([("1", "t-blue")], "chip"),
          ([("List.cons 1 ", "t-blue"), ("[]", "")], "chip")],
         "head: a constructor. Stop.", "t-green", None),
    ]
    y = 34
    for parts, note, ncls, step in rows:
        r = spine(s, y, x0, parts)
        s.text(r[0][0] + 4, r[0][3] + 15, note, 11.5, ncls)
        if step is None:
            y = r[0][3] + 20
            break
        y2 = y + 84
        s.arrow([(x0 + 140, r[0][3] + 22), (x0 + 140, y2 - 4)])
        s.text(x0 + 150, (r[0][3] + y2) / 2 + 8, step, 12)
        y = y2
    s.text(16, y + 20, "twice rode along as an argument (purple) and was", 12, "muted")
    s.text(16, y + 37, "unfolded only once it reached the head.", 12, "muted")
    s.h = y + 50
    s.save("whnf-id.svg")


def flow_box(s, cx, y, lines, cls="chip", w=None, size=13):
    return s.chip(cx, y, lines, size, cls, w=w)


def fig_whnf_loop():
    s = Svg(470, 400, "The whnf loop",
            "whnf runs whnf_core, which does beta, zeta, proj and iota but never "
            "unfolds a definition; then, if the head is a definition, unfolds it "
            "once and goes round again; otherwise it is done.")
    s.text(16, 20, "whnf(e)", 13, weight="bold")
    cx = 170
    b1 = flow_box(s, cx, 40, ["whnf_core(e)", "beta, zeta, proj, iota:", "no unfolding"], "pi", w=250)
    b2 = flow_box(s, cx, b1[3] + 40, ["a def or theorem", "at the head?"], "chip", w=250)
    s.arrow([(cx, b1[3]), (cx, b2[2] - 2)])
    b3 = flow_box(s, cx, b2[3] + 44, ["unfold it, one step", "(delta)"], "head", w=250)
    s.arrow([(cx, b2[3]), (cx, b3[2] - 2)])
    s.text(cx + 8, b2[3] + 26, "yes", 12, "t-orange", weight="bold")
    # back up to whnf_core
    xr = b1[1] + 28
    s.arrow([(b3[1], (b3[2] + b3[3]) / 2), (xr, (b3[2] + b3[3]) / 2), (xr, (b1[2] + b1[3]) / 2),
             (b1[1] + 2, (b1[2] + b1[3]) / 2)])
    s.text(xr + 6, (b1[3] + b3[2]) / 2 + 4, "again", 12, "muted")
    # no: done
    b4 = flow_box(s, 110, b3[3] + 44, ["done: the whnf"], "res")
    ym = (b2[2] + b2[3]) / 2
    s.arrow([(b2[0], ym), (26, ym), (26, (b4[2] + b4[3]) / 2), (b4[0] - 2, (b4[2] + b4[3]) / 2)])
    s.text(30, ym - 6, "no", 12, "t-green", weight="bold")
    s.h = b4[3] + 16
    s.save("whnf-loop.svg")


# --- section 8 ----------------------------------------------------------------
def fig_defeq_steps():
    s = Svg(470, 560, "def eq: four steps",
            "Every comparison runs four steps: a quick check; whnf_core on both "
            "sides; unfold one definition at a head and start again; and when "
            "neither head unfolds, compare the heads and then the arguments, each "
            "pair by the same four steps.")
    s.text(16, 20, "t ≡ s ?   (is_def_eq_core)", 13, weight="bold")
    cx = 200
    w = 300
    b1 = flow_box(s, cx, 36, ["1. quick: the same term?", "both Sorts, both fun, both Pi?"], "chip", w=w)
    b2 = flow_box(s, cx, b1[3] + 34, ["2. whnf_core both sides", "beta and the like, no unfolding"], "chip", w=w)
    b3 = flow_box(s, cx, b2[3] + 34, ["3. a definition at a head?", "unfold one, one step"], "head", w=w)
    b4 = flow_box(s, cx, b3[3] + 44, ["4. compare the heads, then each", "pair of arguments, from 1 (green)"], "pi", w=w)
    b5 = flow_box(s, cx, b4[3] + 34, ["last rules: eta, proof irrelevance,", "structure eta, unit-like, …"], "chip", w=w)
    for a, b in [(b1, b2), (b2, b3), (b4, b5)]:
        s.arrow([(cx, a[3]), (cx, b[2] - 2)])
    s.arrow([(cx, b3[3]), (cx, b4[2] - 2)])
    s.text(cx + 8, b3[3] + 27, "neither unfolds", 12, "muted")
    # 3 loops back to 1
    xr = b1[1] + 22
    s.arrow([(b3[1], (b3[2] + b3[3]) / 2), (xr, (b3[2] + b3[3]) / 2), (xr, (b1[2] + b1[3]) / 2),
             (b1[1] + 2, (b1[2] + b1[3]) / 2)])
    s.text(xr + 6, (b2[2] + b2[3]) / 2 + 4, "back", 11.5, "muted")
    s.text(xr + 6, (b2[2] + b2[3]) / 2 + 18, "to 1", 11.5, "muted")
    s.text(cx + 8, b4[3] + 22, "not equal yet", 12, "muted")
    # 4: each pair is a comparison of its own
    xl = b4[0] - 14
    s.add(f'<path d="M{b4[0]:.1f},{(b4[2] + b4[3]) / 2:.1f} L{xl:.1f},{(b4[2] + b4[3]) / 2:.1f} '
          f'L{xl:.1f},{b1[2] + 12:.1f} L{b1[0] - 2:.1f},{b1[2] + 12:.1f}" class="ok" stroke-dasharray="4 3" '
          f'marker-end="url(#a-ok)"/>')
    y = b5[3] + 26
    s.text(16, y, "“Equal” can come at any step.", 12, "t-green")
    s.text(16, y + 17, "“Different” only after every way to make them equal", 12, "t-orange")
    s.text(16, y + 34, "has failed, the last rules included.", 12, "t-orange")
    s.h = y + 46
    s.save("defeq-steps.svg")


def fig_height():
    s = Svg(470, 300, "Which side to unfold",
            "addTwo [] against twice (List.cons 0) []. addTwo has height 2, built "
            "on twice, height 1. Unfold the higher one: addTwo [] becomes twice "
            "(List.cons 0) [], the same as the other side, and twice is never "
            "unfolded.")
    s.text(16, 20, "addTwo [] ≡ twice (List.cons 0) []", 13, weight="bold")
    s.text(16, 38, "def addTwo (x) := twice (List.cons 0) x", 11.5, "muted")
    r1 = spine(s, 52, 16, [(["addTwo"], "head"), (["[]"], "chip")])
    s.text(r1[-1][1] + 12, 72, "height 2: built on twice", 12, "t-orange")
    s.text(16, r1[0][3] + 22, "≡ ?", 13, "muted", weight="bold")
    r2 = spine(s, r1[0][3] + 34, 16, [(["twice"], "pi"), (["List.cons 0"], "chip"), (["[]"], "chip")])
    s.text(r2[-1][1] + 12, r2[0][2] + 20, "height 1", 12, "t-blue")
    y = r2[0][3] + 16
    s.arrow([(40, y), (40, y + 38)])
    s.badge(26, y + 19, 3)
    s.text(52, y + 16, "unfold the higher one, addTwo:", 12)
    s.text(52, y + 32, "addTwo [] ⇒ twice (List.cons 0) []", 12, "muted")
    y += 48
    r3 = spine(s, y, 16, [(["twice"], "pi"), (["List.cons 0"], "chip"), (["[]"], "chip")])
    s.text(r3[-1][1] + 12, y + 20, "≡ the right side", 12, "t-green", weight="bold")
    s.text(16, r3[0][3] + 22, "1. the same term: equal. twice was never unfolded.", 12, "muted")
    s.h = r3[0][3] + 34
    s.save("height.svg")


def fig_eta():
    s = Svg(470, 470, "Equal without computing",
            "Eta: fun x => Nat.succ x against Nat.succ. Wrap Nat.succ as fun x => "
            "Nat.succ x, then compare the two funs: domains, then bodies with the "
            "same FVar in both. Proof irrelevance: a and b are proofs of the same "
            "proposition, so they are equal, and the proofs are not looked at.")
    s.text(16, 20, "eta: fun x => Nat.succ x ≡ Nat.succ", 13, weight="bold")
    s.text(16, 40, "1–4: a fun against a constructor, nothing to compute.", 12, "muted")
    s.arrow([(40, 50), (40, 82)])
    s.text(52, 64, "last rules, eta: make the other side a fun", 12)
    s.text(52, 80, "Nat.succ ⇒ fun x => Nat.succ x", 12, "muted")
    r = s.chip(16 + 120, 92, ["fun (x : Nat) => Nat.succ x"], 13, "bindB", w=240)
    s.text(r[1] + 10, 112, "the left side", 11.5, "muted")
    r2 = s.chip(16 + 120, 130, ["fun (x : Nat) => Nat.succ x"], 13, "bindB", w=240)
    s.text(r2[1] + 10, 150, "was Nat.succ", 11.5, "muted")
    s.text(16, 186, "both fun, so the binder rule (§4):", 12)
    s.text(36, 204, "domain", 11.5, "muted", "middle")
    s.text(66, 204, "body, x an FVar in both", 11.5, "muted")
    pairs(s, 210, 262, 16, [("Nat", "chip"), ("Nat.succ x", "chip")],
          [("Nat", "chip"), ("Nat.succ x", "chip")], ["≡", "≡"])
    s.text(260, 250, "Equal.", 13, "t-green", weight="bold")
    s.h = 300
    s.save("eta.svg")
    s = Svg(470, 200, "Proof irrelevance",
            "a and b are proofs of the same proposition, 1 = 1, so they are equal, "
            "and the proofs are not looked at.")
    y = 20
    s.text(16, y, "proof irrelevance: a ≡ b", 13, weight="bold")
    s.text(16, y + 18, "theorem a : 1 = 1 := rfl,  theorem b : 1 = 1 := Eq.refl 1", 11.5, "muted")
    ra = s.chip(70, y + 36, ["a"], 13, "chip", w=60)
    rb = s.chip(330, y + 36, ["b"], 13, "chip", w=60)
    ta = s.chip(70, y + 106, ["1 = 1"], 13, "chip", w=80)
    tb = s.chip(330, y + 106, ["1 = 1"], 13, "chip", w=80)
    for r, t in [(ra, ta), (rb, tb)]:
        cx = (r[0] + r[1]) / 2
        s.arrow([(cx, r[3]), (cx, t[2] - 2)])
        s.text(cx + 6, (r[3] + t[2]) / 2 + 4, "infer", 11.5, "muted")
    s.add(f'<line x1="{ta[1]:.1f}" y1="{(ta[2] + ta[3]) / 2:.1f}" x2="{tb[0]:.1f}" y2="{(tb[2] + tb[3]) / 2:.1f}" '
          f'class="ok" stroke-dasharray="3 3"/>')
    s.text(200, (ta[2] + ta[3]) / 2 - 6, "≡ ✓ a Prop", 12, "t-green", "middle", weight="bold")
    s.text(16, ta[3] + 26, "Two proofs of the same proposition: equal,", 12, "muted")
    s.text(16, ta[3] + 42, "and the proofs themselves are never looked at.", 12, "muted")
    s.h = ta[3] + 54
    s.save("proof-irrel.svg")


# --- section 9 ----------------------------------------------------------------
def fig_check_decl():
    s = Svg(470, 400, "Checking a declaration",
            "theorem t : L = [1, 1, 2, 2] := rfl takes four checks: the type is a "
            "type, it is a proposition, infer the value, and def eq of that with "
            "the stated type.")
    s.text(16, 20, "theorem t : L = [1, 1, 2, 2] := rfl", 13, weight="bold")
    steps = [("1", "check(L = [1, 1, 2, 2])", "= Prop: a type ✓", "infer"),
             ("2", "Prop is Sort 0", "a theorem states a proposition ✓", "level"),
             ("3", "check(@rfl (List Nat) L)", "= L = L", "infer"),
             ("4", "L = L ≡ L = [1, 1, 2, 2]", "the value has the stated type ✓", "def eq")]
    y = 40
    tagcls = {"infer": "pi", "def eq": "res", "level": "chip"}
    for n, what, res, tag in steps:
        s.badge(26, y + 20, int(n))
        r = s.chip(46 + 120, y, [what], 13, "chip", w=240)
        s.chip(r[1] + 40, y + 4, [tag], 11, tagcls[tag], w=60)
        s.text(46, y + 46, res, 12, "t-green")
        y += 68
    s.text(16, y + 6, "Tags: which of the three questions (§1) the step asks.", 12, "muted")
    s.h = y + 18
    s.save("check-decl.svg")


def fig_file_order():
    s = Svg(470, 330, "File order",
            "Declarations are checked in file order, and each may use only the "
            "ones before it. def loop : Nat := loop uses itself, which is not "
            "declared yet: rejected.")
    decls = [("inductive Nat", "chip"), ("inductive List", "chip"),
             ("def twice … : List Nat …", "chip"), ("theorem t : twice … = …", "chip"),
             ("def loop : Nat := loop", "same")]
    y = 30
    rs = []
    for d, cls in decls:
        r = s.chip(16 + 130, y, [d], 13, cls, w=260)
        rs.append(r)
        y += 52
    # two uses Nat, t uses id? use arrows up from two to Nat, t to two
    for src, dst, off in [(2, 1, 18), (3, 2, 30)]:
        a, b = rs[src], rs[dst]
        xa = a[1] + off
        s.arrow([(a[1], (a[2] + a[3]) / 2), (xa, (a[2] + a[3]) / 2), (xa, (b[2] + b[3]) / 2 + 4),
                 (b[1] + 2, (b[2] + b[3]) / 2 + 4)], cls="ok", marker="a-ok")
    s.text(rs[1][1] + 40, (rs[2][2] + rs[3][3]) / 2 + 8, "uses one", 12, "t-green")
    s.text(rs[1][1] + 40, (rs[2][2] + rs[3][3]) / 2 + 24, "before ✓", 12, "t-green")
    lp = rs[4]
    xl = lp[1] + 18
    s.add(f'<path d="M{lp[1]:.1f},{(lp[2] + lp[3]) / 2 + 4:.1f} L{xl:.1f},{(lp[2] + lp[3]) / 2 + 4:.1f} '
          f'L{xl:.1f},{lp[2] - 10:.1f} L{lp[1] - 30:.1f},{lp[2] - 10:.1f} L{lp[1] - 30:.1f},{lp[2] - 2:.1f}" '
          f'class="bad" marker-end="url(#a-bad)"/>')
    s.text(xl + 8, lp[2] + 16, "✗ uses itself:", 12, "t-red")
    s.text(xl + 8, lp[2] + 32, "not declared yet", 12, "t-red")
    s.text(16, lp[3] + 26, "So no term refers to itself: no recursion in the kernel.", 12, "muted")
    s.h = lp[3] + 38
    s.save("file-order.svg")


# --- rich chips: text in several colours -------------------------------------
def rich_chip(s, x, y, parts, cls="chip", size=13, w=None):
    """A box with its left edge at x; parts: [(text, text class)]."""
    n = sum(len(t) for t, _ in parts)
    w = w or n * CW * size + 16
    h = size * 1.35 + 10
    s.add(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="5" class="{cls}"/>')
    tx = x + 8
    for t, tc in parts:
        if t.strip():
            s.text(tx, y + 5 + size * 1.05, t, size, tc)
        tx += len(t) * CW * size
    return (x, x + w, y, y + h)


# --- section 10 ---------------------------------------------------------------
def fig_inductive_adds():
    s = Svg(470, 260, "An inductive type adds to a list",
            "inductive Nat adds Nat to the band of Type. Its values are what the "
            "constructors build: zero, succ zero, and so on.")
    s.text(16, 20, "inductive Nat : Type | zero : Nat | succ : Nat → Nat", 12, weight="bold")
    y = 34
    s.add(f'<rect x="16" y="{y}" width="438" height="58" rx="6" class="chip"/>')
    s.text(28, y + 24, "Sort 1", 13, weight="bold")
    s.text(28, y + 42, "= Type", 12, "muted")
    x = 120
    for it, cls in [("Bool", "chip"), ("List Bool", "chip"), ("Nat", "new")]:
        w = len(it) * CW * 13 + 16
        r = s.chip(x + w / 2, y + 14, [it], 13, cls, w=w)
        if it == "Nat":
            nat = r
            s.text(r[1] + 8, y + 33, "← new", 12, "t-orange", weight="bold")
        x += w + 10
    y2 = y + 104
    xs = 16
    tops = []
    for t in ["zero", "succ zero", "succ (succ zero)", "…"]:
        w = len(t) * CW * 13 + 16
        r = s.chip(xs + w / 2, y2, [t], 13, "chip" if t != "…" else "same", w=w)
        tops.append(r)
        xs += w + 10
    ncx = (nat[0] + nat[1]) / 2
    for r in tops[:3]:
        cx = (r[0] + r[1]) / 2
        s.add(f'<path d="M{cx:.1f},{r[2]:.1f} L{ncx:.1f},{nat[3] + 2:.1f}" class="ok" marker-end="url(#a-ok)"/>')
    s.text(16, y2 + 46, "its values: what the constructors build (arrow: has type)", 12, "muted")
    y3 = y2 + 76
    s.text(16, y3, "fields: what a constructor takes, and its value holds.", 12)
    s.text(16, y3 + 17, "succ holds one Nat; zero holds nothing.", 12, "muted")
    s.h = y3 + 30
    s.save("inductive-adds.svg")


def fig_params_fields():
    s = Svg(470, 470, "Parameters, fields and indices",
            "Three constructors, binder by binder. Parameters come first and are "
            "the same in every constructor; fields are what a value holds; the "
            "result repeats the parameters as they are, and fills the indices.")
    s.text(16, 20, "A constructor's type, binder by binder", 13, weight="bold")
    cols = [
        ("List.cons", [([("{α : Type}", "")], "pi"), ([("(head : α)", "")], "chip"),
                       ([("(tail : List α)", "")], "chip"), ([("List ", ""), ("α", "t-blue")], "res")]),
        ("Vec.cons", [([("{α : Type}", "")], "pi"), ([("{n : Nat}", "")], "chip"), ([("(a : α)", "")], "chip"),
                      ([("(v : Vec α n)", "")], "chip"),
                      ([("Vec ", ""), ("α", "t-blue"), (" ", ""), ("(n+1)", "t-orange")], "res")]),
        ("Eq.refl", [([("{α : Sort u}", "")], "pi"), ([("{a : α}", "")], "pi"),
                     ([("Eq ", ""), ("a", "t-blue"), (" ", ""), ("a", "t-orange")], "res")]),
    ]
    size = 12
    colw = 140
    x = 16
    y0 = 52
    for name, parts in cols:
        s.text(x + colw / 2, y0 - 8, name, 12.5, "", "middle", weight="bold")
        y = y0
        for i, (rich, cls) in enumerate(parts):
            if i == len(parts) - 1:
                s.text(x + colw / 2, y + 6, "↓ returns", 11, "muted", "middle")
                y += 16
            rich_chip(s, x, y, rich, cls, size, w=colw)
            y += 34
        x += colw + 9
    y = y0 + 6 * 34 + 14
    rows = [("pi", "", "parameter: fixed outside, the same in every constructor"),
            ("chip", "", "field: what a value holds"),
            ("res", "", "result: the type of the block, with")]
    for cls, _, text in rows:
        s.add(f'<rect x="16" y="{y - 11}" width="22" height="14" rx="3" class="{cls}"/>')
        s.text(46, y, text, 11.5, "muted")
        y += 19
    s.text(46, y, "", 11.5)
    s.add(f'<text x="46" y="{y:.1f}" font-size="11.5" xml:space="preserve"><tspan class="t-blue">blue</tspan>'
          f'<tspan class="muted">: a parameter as it is,  </tspan><tspan class="t-orange">orange</tspan>'
          f'<tspan class="muted">: an index it fills</tspan></text>')
    y += 30
    s.add(f'<rect x="16" y="{y}" width="438" height="112" rx="6" class="box"/>')
    s.text(28, y + 20, "Like a C++ template:", 12, weight="bold")
    code = [("template <typename α>", "t-blue", "parameter: in the type"),
            ("struct Cons {", "", ""),
            ("  α head;", "", "fields: each value"),
            ("  List<α> tail;", "", "holds its own"),
            ("};", "", "")]
    for i, (c, cc, note) in enumerate(code):
        s.text(28, y + 40 + i * 15, c, 12, cc)
        if note:
            s.text(232, y + 40 + i * 15, note, 11.5, "muted")
    s.h = y + 124
    s.save("params-fields.svg")


def fig_mutual():
    s = Svg(470, 210, "Mutual types",
            "Ev.succ has a field of type Od n, and Od.succ a field of type Ev n: "
            "neither type can come first, so they are one block.")
    s.text(16, 18, "mutual: Ev and Od, one block", 13, weight="bold")
    size = 12.5
    cw = CW * size
    boxes = [(16, "Ev : Nat → Prop", [[("zero : Ev 0", "")], [("succ : ", ""), ("Od n", "t-green"), (" → Ev (n+1)", "")]]),
             (248, "Od : Nat → Prop", [[("succ : ", ""), ("Ev n", "t-green"), (" → Od (n+1)", "")]])]
    marks = {}
    for x, title, lines in boxes:
        s.add(f'<rect x="{x}" y="44" width="206" height="96" rx="6" class="pi"/>')
        s.text(x + 12, 66, title, 13, weight="bold")
        for i, parts in enumerate(lines):
            tx = x + 12
            yy = 92 + i * 22
            for t, c in parts:
                s.add(f'<text x="{tx:.1f}" y="{yy}" font-size="{size}" xml:space="preserve"'
                      f'{" class=" + chr(34) + c + chr(34) if c else ""}>{escape(t)}</text>')
                if c:
                    marks[title[:2]] = (tx + len(t) * cw / 2, yy)
                tx += len(t) * cw
    # Ev.succ's field Od n points at Od (below); Od.succ's field Ev n at Ev (above)
    ex, ey = marks["Ev"]
    s.arrow([(ex, ey + 6), (ex, 152), (300, 152), (300, 142)], cls="ok", marker="a-ok")
    ox, oy = marks["Od"]
    s.arrow([(ox, oy + 6), (ox, 166), (60, 166), (60, 142)], cls="ok", marker="a-ok")
    s.text(16, 194, "Green: a field whose type is the other type of the block.", 12, "muted")
    s.h = 206
    s.save("mutual.svg")


def fig_positivity():
    s = Svg(470, 330, "Positivity",
            "In the type of each field, the type being declared may appear only at "
            "the far right. The field's own arrows count: in Nat → T → T, the "
            "first T is left of an arrow.")
    s.text(16, 20, "inductive T, constructor mk : (field) → T", 13, weight="bold")
    s.text(16, 38, "look inside the field's type (dashed box):", 12, "muted")
    size = 15
    cw = CW * size
    rows = [
        ([("mk", ""), (":", "muted"), ("(Nat", ""), ("→", "muted"), ("T)", "t-green"), ("→", "muted"), ("T", "muted")],
         (2, 4), True, ["T only at the far right"]),
        ([("mk", ""), (":", "muted"), ("(T", "t-red"), ("→", "muted"), ("False)", ""), ("→", "muted"), ("T", "muted")],
         (2, 4), False, ["T left of an arrow"]),
        ([("mk", ""), (":", "muted"), ("(Nat", ""), ("→", "muted"), ("T", "t-red"), ("→", "muted"), ("T)", "t-green"),
          ("→", "muted"), ("T", "muted")],
         (2, 6), False, ["T left of the field's", "own arrow: easy to miss"]),
    ]
    y = 80
    for toks, (a, b), ok, note in rows:
        n = tokens(s, 16, y, toks, size)
        x0, x1 = n[a][0] - 4, n[b][1] + 4
        s.add(f'<rect x="{x0:.1f}" y="{y - 19:.1f}" width="{x1 - x0:.1f}" height="27" rx="4" class="box" '
              f'stroke-dasharray="4 3"/>')
        s.text(290, y - 2, ("✓ " if ok else "✗ ") + ("allowed" if ok else "rejected"), 12.5,
               "t-green" if ok else "t-red", weight="bold")
        for i, line in enumerate(note):
            s.text(290, y + 14 + 14 * i, line, 11.5, "muted")
        y += 64
    s.text(16, y - 10, "The last T, after the field, is the constructor's result:", 12, "muted")
    s.text(16, y + 7, "it does not count. Inside the field, a T left of an", 12, "muted")
    s.text(16, y + 24, "arrow would let a value take a T in (Bad, below).", 12, "muted")
    s.h = y + 36
    s.save("positivity.svg")


# --- section 11 ---------------------------------------------------------------
def fig_recipe():
    s = Svg(470, 400, "The recursor recipe",
            "Vec.rec, part by part: the parameter, the motive, one minor premise per "
            "constructor, the index, the major premise, and the result.")
    s.text(16, 20, "@Vec.rec, part by part", 13, weight="bold")
    parts = [(1, "parameter", "pi", [["{α : Type}"]]),
             (2, "motive", "bindB", [["{motive : (n : Nat) →", "  Vec α n → Sort u}"]]),
             (3, "minor: nil", "head", [["motive 0 nil"]]),
             (3, "minor: cons", "head", [["{n : Nat} → (a : α) →", "(v : Vec α n) → motive n v →",
                                         "motive (n + 1) (cons a v)"]]),
             (4, "index", "chip", [["{n : Nat}"]]),
             (5, "major", "res", [["(t : Vec α n)"]]),
             (6, "result", "res", [["motive n t"]])]
    y = 36
    for n, label, cls, [lines] in parts:
        s.badge(26, y + 13, n)
        s.text(42, y + 17, label, 12, "muted")
        w = 300
        r = s.chip(140 + w / 2, y, lines, 12.5, cls, w=w)
        y = r[3] + 8
    s.text(16, y + 14, "Every recursor has these six parts; Nat.rec has no", 12, "muted")
    s.text(16, y + 31, "parameter and no index, and List.rec no index.", 12, "muted")
    s.h = y + 44
    s.save("recipe.svg")


def fig_minor():
    s = Svg(470, 330, "A minor premise from a constructor",
            "Vec.cons's type gives the cons case of Vec.rec: the parameter is "
            "dropped, the fields are copied, the recursive field v gets an IH, and "
            "the result becomes the motive at the result's index and at the "
            "constructor applied to its fields.")
    s.text(16, 20, "Vec.cons  →  the cons case of Vec.rec", 13, weight="bold")
    s.text(16, 40, "constructor", 11.5, "muted")
    s.text(232, 40, "minor premise", 11.5, "muted")
    rows = [("{α : Type}", None, "the recursor's own α"),
            ("{n : Nat}", "{n : Nat}", None),
            ("(a : α)", "(a : α)", None),
            ("(v : Vec α n)", "(v : Vec α n)", None),
            (None, "motive n v", "IH: v is a Vec"),
            ("Vec α (n+1)", "motive (n+1) (cons a v)", None)]
    y = 50
    for left, right, note in rows:
        if left:
            r1 = s.chip(16 + 70, y, [left], 12.5, "res" if left.startswith("Vec α (") else "chip", w=140)
        if right:
            cls = "head" if right.startswith("motive n v") else ("res" if right.startswith("motive (") else "chip")
            r2 = s.chip(232 + 110, y, [right], 12.5, cls, w=220)
        if left and right:
            s.arrow([(r1[1], (r1[2] + r1[3]) / 2), (r2[0] - 2, (r2[2] + r2[3]) / 2)])
        elif left:
            s.text(r1[1] + 12, y + 18, "dropped: " + note, 11.5, "muted")
        else:
            s.text(232 - 8, y + 18, "new, " + note + " →", 11.5, "t-orange", "end")
        y += 40
    s.text(16, y + 10, "The index n+1 is copied from the constructor's result;", 12, "muted")
    s.text(16, y + 27, "the motive gets the constructor applied: cons a v.", 12, "muted")
    s.h = y + 40
    s.save("minor.svg")


def fig_large_elim():
    s = Svg(470, 330, "Why Or eliminates only into Prop",
            "If Or.rec could build a Bool, which (Or.inl h) would be true and "
            "which (Or.inr h) false; but the two proofs are equal by proof "
            "irrelevance, so true ≡ false.")
    s.text(16, 20, "Suppose Or.rec could build a Bool:", 13, weight="bold")
    s.text(16, 38, "which (t : a ∨ a) : Bool := Or.rec (fun _ => true) (fun _ => false) t", 10.5, "muted")
    l = s.chip(110, 60, ["Or.inl h"], 13, "chip", w=120)
    r = s.chip(340, 60, ["Or.inr h"], 13, "chip", w=120)
    my = (l[2] + l[3]) / 2
    s.add(f'<line x1="{l[1]:.1f}" y1="{my:.1f}" x2="{r[0]:.1f}" y2="{my:.1f}" class="ok" stroke-dasharray="3 3"/>')
    s.text(225, my - 8, "≡ ✓", 12, "t-green", "middle", weight="bold")
    s.text(225, my + 22, "both proofs of a ∨ a:", 11.5, "t-green", "middle")
    s.text(225, my + 36, "proof irrelevance", 11.5, "t-green", "middle")
    lt = s.chip(110, 160, ["true"], 13, "chip", w=120)
    rt = s.chip(340, 160, ["false"], 13, "chip", w=120)
    for a, b in [(l, lt), (r, rt)]:
        cx = (a[0] + a[1]) / 2
        s.arrow([(cx, a[3]), (cx, b[2] - 2)])
        s.text(cx + 6, (a[3] + b[2]) / 2 + 4, "which", 11.5, "muted")
    my2 = (lt[2] + lt[3]) / 2
    s.add(f'<line x1="{lt[1]:.1f}" y1="{my2:.1f}" x2="{rt[0]:.1f}" y2="{my2:.1f}" class="bad" stroke-dasharray="3 3"/>')
    s.text(225, my2 - 8, "≡ ✗", 12, "t-red", "middle", weight="bold")
    s.text(225, my2 + 22, "equal inputs, equal outputs:", 11.5, "t-red", "middle")
    s.text(225, my2 + 36, "true ≡ false", 11.5, "t-red", "middle")
    s.text(16, lt[3] + 64, "So a proof must not tell which constructor made it:", 12, "muted")
    s.text(16, lt[3] + 81, "Or.rec builds only proofs (its motive goes into Prop).", 12, "muted")
    s.h = lt[3] + 94
    s.save("large-elim.svg")


# --- section 12 ---------------------------------------------------------------
def fig_iota():
    s = Svg(470, 420, "iota, step by step",
            "Nat.rec M 0 s 2: the arguments split into motive, minor premises and "
            "major premise. The major is succ 1, so succ's rule takes M, 0, s and "
            "the field 1; beta gives s 1 (Nat.rec M 0 s 1).")
    s.text(16, 20, "whnf( Nat.rec M 0 s 2 )", 13, weight="bold")
    s.text(16, 38, "M: the motive; 0 and s: the cases; 2: the major premise", 11.5, "muted")
    x0 = 16
    r1 = spine(s, 50, x0, [(["Nat.rec"], "head"), (["M"], "bindB"), (["0"], "head"), (["s"], "head"),
                            (["2"], "res")])
    for i, lab in [(1, "motive"), (2, "minors"), (4, "major")]:
        s.text((r1[i][0] + r1[i][1]) / 2 + (14 if i == 2 else 0), r1[i][3] + 15, lab, 11, "muted", "middle")
    y = r1[0][3] + 26
    s.arrow([(40, y), (40, y + 40)])
    s.text(52, y + 14, "iota: 2 is succ 1, so take succ's rule,", 12)
    s.text(52, y + 30, "and give it M 0 s and the field 1", 12, "muted")
    y += 52
    r2 = spine(s, y, x0, [(["fun motive z s n =>", "s n (Nat.rec motive z s n)"], "head"),
                           (["M"], "bindB"), (["0"], "chip"), (["s"], "chip"), (["1"], "res")])
    s.text(r2[4][0], r2[4][3] + 15, "field", 11, "muted")
    y = r2[0][3] + 18
    s.arrow([(40, y), (40, y + 34)])
    s.text(52, y + 22, "beta", 12)
    y += 44
    r3 = spine(s, y, x0, [(["s"], "head"), (["1"], "chip"), (["Nat.rec M 0 s 1"], "chip")])
    s.text(r3[2][1] + 10, y + 20, "← one step down", 11.5, "muted")
    y = r3[0][3] + 18
    s.arrow([(40, y), (40, y + 34)])
    s.text(52, y + 22, "beta: s is fun _ ih => succ (succ ih)", 12)
    y += 44
    r4 = spine(s, y, x0, [([("Nat.succ", "t-blue")], "stop"), (["Nat.succ (Nat.rec M 0 s 1)"], "chip")])
    s.text(r4[0][0] + 4, r4[0][3] + 15, "head: a constructor. Stop.", 11.5, "t-green")
    s.h = r4[0][3] + 26
    s.save("iota.svg")


def fig_eta_first():
    s = Svg(470, 360, "Eta before computing",
            "Prod.rec M g loopPair: computing loopPair never ends. Eta needs none "
            "of it: loopPair is a pair, Prod.mk loopPair.1 loopPair.2; iota takes "
            "the rule; beta gives 1.")
    s.text(16, 20, "whnf( Prod.rec M g loopPair )", 13, weight="bold")
    x0 = 16
    r1 = spine(s, 34, x0, [(["Prod.rec"], "head"), (["M"], "bindB"), (["g"], "chip"), (["loopPair"], "res")])
    mx = (r1[3][0] + r1[3][1]) / 2
    s.arrow([(r1[3][1], (r1[3][2] + r1[3][3]) / 2), (r1[3][1] + 40, (r1[3][2] + r1[3][3]) / 2)],
            cls="bad", marker="a-bad")
    s.text(r1[3][1] + 46, (r1[3][2] + r1[3][3]) / 2 - 2, "whnf it first?", 11.5, "t-red")
    s.text(r1[3][1] + 46, (r1[3][2] + r1[3][3]) / 2 + 13, "never ends ✗", 11.5, "t-red")
    y = r1[0][3] + 14
    s.arrow([(40, y), (40, y + 40)], cls="ok", marker="a-ok")
    s.text(52, y + 16, "eta: loopPair has a structure type,", 12, "t-green")
    s.text(52, y + 32, "so it is Prod.mk of its own fields", 12, "t-green")
    y += 50
    r2 = spine(s, y, x0, [(["Prod.rec"], "head"), (["M"], "bindB"), (["g"], "chip"),
                           (["Prod.mk loopPair.1 loopPair.2"], "res")])
    y = r2[0][3] + 14
    s.arrow([(40, y), (40, y + 32)])
    s.text(52, y + 21, "iota: the rule for Prod.mk", 12)
    y += 42
    r3 = spine(s, y, x0, [(["g"], "head"), (["loopPair.1"], "chip"), (["loopPair.2"], "chip")])
    y = r3[0][3] + 14
    s.arrow([(40, y), (40, y + 32)])
    s.text(52, y + 21, "beta: g is fun _ _ => 1", 12)
    y += 42
    r4 = s.chip(16 + 20, y, ["1"], 13, "res", w=40)
    s.text(r4[1] + 12, y + 20, "loopPair was never computed.", 12, "t-green")
    s.h = r4[3] + 14
    s.save("eta-first.svg")


def fig_unit_like():
    s = Svg(470, 480, "Unit-like types",
            "Is Foo Nat Unit unit-like? Put the parameters in: its fields are Unit, "
            "Unit, True and Nat = Unit, each unit-like or a proof, so yes. Then any "
            "p q : Foo Nat Unit are equal: by structure eta, each is Foo.mk of its "
            "fields, and the fields are equal pair by pair.")
    s.text(16, 20, "Is Foo Nat Unit unit-like?", 13, weight="bold")
    s.text(16, 38, "Foo.mk's fields, with A := Nat, B := Unit put in:", 12, "muted")
    rows = [("foo : Unit", "unit-like: a structure, no fields", "res"),
            ("bar : Unit", "unit-like", "res"),
            ("baz : True", "a proof: True is a Prop", "pi"),
            ("barf : Nat = Unit", "a proof: an Eq is a Prop", "pi")]
    y = 50
    for f, why, cls in rows:
        r = s.chip(16 + 90, y, [f], 13, cls, w=180)
        s.text(r[1] + 12, y + 19, "✓ " + why, 11.5, "t-green")
        y += 38
    s.text(16, y + 12, "Every field has at most one value: yes. (Foo Nat Nat: no,", 12)
    s.text(16, y + 29, "foo : Nat could be 0 or 1.)", 12)
    y += 54
    s.add(f'<line x1="16" y1="{y}" x2="454" y2="{y}" class="rule"/>')
    y += 26
    s.text(16, y, "Why p ≡ q, for p q : Foo Nat Unit", 13, weight="bold")
    s.text(16, y + 18, "structure eta on both sides, then field by field:", 12, "muted")
    pairs(s, y + 30, y + 92, 16,
          [("Foo.mk", "head"), ("p.1", "chip"), ("p.2", "chip"), ("p.3", "chip"), ("p.4", "chip")],
          [("Foo.mk", "head"), ("q.1", "chip"), ("q.2", "chip"), ("q.3", "chip"), ("q.4", "chip")],
          ["≡", "≡ unit", "≡ unit", "≡ irrel", "≡ irrel"], minw=72)
    yb = y + 92 + 46
    s.text(16, yb, "No new rule: the old ones prove it. def eq just cannot", 12, "muted")
    s.text(16, yb + 17, "start from two variables, so it checks the type instead.", 12, "muted")
    s.h = yb + 30
    s.save("unit-like.svg")


# --- section 13 ---------------------------------------------------------------
def fig_quot():
    s = Svg(470, 400, "A quotient: parity",
            "Quot.mk sends each natural to its class: the even ones to one, the odd "
            "ones to the other. Quot.lift f h takes a class to f of any member; h "
            "proves that related members give the same result.")
    s.text(16, 20, "Parity := Quot sameParity", 13, weight="bold")
    s.text(16, 38, "sameParity a b := a % 2 = b % 2", 11.5, "muted")
    y = 54
    evens, odds = ["0", "2", "4"], ["1", "3", "5"]
    ev_box = (16, 230)
    od_box = (240, 454)
    rs = {}
    for xs, (x0, x1) in [(evens, ev_box), (odds, od_box)]:
        step = (x1 - x0) / len(xs)
        for i, n in enumerate(xs):
            rs[n] = s.chip(x0 + step * (i + 0.5), y, [n], 13, "chip", w=36)
    s.text(454, y + 46, "…", 13, "muted", "end")
    yb = y + 84
    for (x0, x1), name, members in [(ev_box, "the even class", "Quot.mk r 0 = Quot.mk r 2 = …"),
                                    (od_box, "the odd class", "Quot.mk r 1 = Quot.mk r 3 = …")]:
        s.add(f'<rect x="{x0}" y="{yb}" width="{x1 - x0}" height="52" rx="6" class="pi"/>')
        s.text((x0 + x1) / 2, yb + 21, name, 12.5, "", "middle", weight="bold")
        s.text((x0 + x1) / 2, yb + 40, members, 10.5, "muted", "middle")
    for n in evens + odds:
        r = rs[n]
        cx = (r[0] + r[1]) / 2
        s.arrow([(cx, r[3]), (cx, yb - 2)])
    s.text(58, y + 62, "Quot.mk", 11.5, "muted")
    yv = yb + 104
    out = {}
    for (x0, x1), v in [(ev_box, "false"), (od_box, "true")]:
        cx = (x0 + x1) / 2
        out[v] = s.chip(cx, yv, [v], 13, "res", w=70)
        s.arrow([(cx, yb + 52), (cx, yv - 2)], cls="ok", marker="a-ok")
        s.text(cx + 8, yb + 80, "Quot.lift f h", 11.5, "t-green")
    s.text(16, yv + 54, "f a := a % 2 == 1, on any member of the class.", 12)
    s.text(16, yv + 72, "h proves f gives related members the same result:", 12, "muted")
    s.text(16, yv + 89, "without it, f could tell 1 from 3, and mk 1 = mk 3", 12, "muted")
    s.text(16, yv + 106, "would then prove 1 = 3.", 12, "muted")
    s.h = yv + 118
    s.save("quot.svg")


def fig_quot_lift():
    s = Svg(470, 300, "The lift rule",
            "isOdd (Quot.mk _ 3): delta gives Quot.lift f h (Quot.mk _ 3); lift "
            "meets mk, so the rule gives f 3; beta and computing give true.")
    s.text(16, 20, "whnf( isOdd (Quot.mk _ 3) )", 13, weight="bold")
    s.text(16, 38, "f := fun a => a % 2 == 1", 11.5, "muted")
    x0 = 16
    rows = [([(["isOdd"], "head"), (["Quot.mk _ 3"], "res")], "delta: unfold isOdd"),
            ([(["Quot.lift"], "head"), (["f"], "chip"), (["h"], "chip"), (["Quot.mk _ 3"], "res")],
             "lift meets mk: the rule gives f 3"),
            ([(["f"], "head"), (["3"], "chip")], "beta, and 3 % 2 == 1"),
            ([([("true", "t-blue")], "stop")], None)]
    y = 50
    for parts, step in rows:
        r = spine(s, y, x0, parts)
        if step is None:
            s.text(r[0][1] + 12, y + 20, "a constructor of Bool: stop.", 11.5, "t-green")
            y = r[0][3]
            break
        y2 = y + 70
        s.arrow([(40, r[0][3] + 8), (40, y2 - 4)])
        s.text(52, (r[0][3] + y2) / 2 + 6, step, 12)
        y = y2
    s.h = y + 14
    s.save("quot-lift.svg")


# --- section 14 ---------------------------------------------------------------
def fig_literal():
    s = Svg(470, 260, "Literals",
            "The literal 5 means succ (succ (succ (succ (succ zero)))). A rule that "
            "needs a constructor opens one layer, succ 4, and 4 stays a literal.")
    s.text(16, 20, "5, a NatLit node", 13, weight="bold")
    r5 = s.chip(36, 36, ["5"], 13, "new", w=40)
    s.text(r5[1] + 10, 56, "holds the digits", 11.5, "muted")
    y = r5[3] + 14
    s.arrow([(36, y), (36, y + 40)])
    s.text(48, y + 16, "a rule needs a constructor (iota, def eq):", 12)
    s.text(48, y + 32, "open one layer", 12, "muted")
    y += 50
    r = spine(s, y, 16, [([("Nat.succ", "t-blue")], "stop"), (["4"], "new")])
    s.text(r[1][1] + 10, y + 20, "4 is still a literal", 11.5, "t-orange")
    y = r[0][3] + 24
    s.add(f'<line x1="16" y1="{y}" x2="454" y2="{y}" class="rule"/>')
    s.text(16, y + 22, "never built: succ (succ (succ (succ (succ zero))))", 12, "muted")
    s.text(16, y + 40, "Arithmetic on literals (+, *, %, …) is done on the digits,", 12, "muted")
    s.text(16, y + 57, "not layer by layer (GMP; design.md).", 12, "muted")
    s.h = y + 70
    s.save("literal.svg")


# --- section 15 ---------------------------------------------------------------
def fig_nested():
    s = Svg(470, 420, "Nested inductive types",
            "Tree's constructor takes a List Tree. Write List out for Tree by hand, "
            "as ListTree: Tree and ListTree form a mutual block, checked as usual. "
            "ListTree stands for List Tree, and the recursors say List Tree.")
    s.text(16, 20, "inductive Tree | node : List Tree → Tree", 13, weight="bold")
    s.text(16, 38, "Tree inside another inductive type, as List's parameter", 11.5, "muted")
    y = 54
    s.arrow([(40, y), (40, y + 40)])
    s.badge(26, y + 20, 1)
    s.text(52, y + 16, "write List out for Tree, with α := Tree,", 12)
    s.text(52, y + 32, "under a new name, ListTree", 12, "muted")
    y += 52
    s.add(f'<rect x="16" y="{y}" width="438" height="112" rx="6" class="pi"/>')
    s.text(28, y + 22, "mutual", 12.5, "muted")
    lines = [[("inductive Tree", ""), ("     | node : ", "muted"), ("ListTree", "t-orange"), (" → Tree", "")],
             [("inductive ", ""), ("ListTree", "t-orange"), (" | nil  : ", "muted"), ("ListTree", "t-orange")],
             [("                   | cons : Tree → ", "muted"), ("ListTree", "t-orange")],
             [("                            → ", "muted"), ("ListTree", "t-orange")]]
    cw = CW * 12.5
    for i, parts in enumerate(lines):
        tx = 28
        for t, c in parts:
            cls = f' class="{c}"' if c else ""
            s.add(f'<text x="{tx:.1f}" y="{y + 44 + i * 18}" font-size="12.5" xml:space="preserve"{cls}>'
                  f'{escape(t)}</text>')
            tx += len(t) * cw
    y += 124
    s.arrow([(40, y), (40, y + 40)])
    s.badge(26, y + 20, 2)
    s.text(52, y + 16, "check the block as usual (§10, §11):", 12)
    s.text(52, y + 32, "positivity, universes, recursors", 12, "muted")
    y += 52
    s.arrow([(40, y), (40, y + 40)])
    s.badge(26, y + 20, 3)
    s.text(52, y + 16, "ListTree stands for List Tree:", 12)
    s.text(52, y + 32, "the recursors say List Tree", 12, "muted")
    y += 52
    r = s.chip(16 + 170, y, ["motive_2 : List Tree → Sort u"], 13, "res", w=340)
    s.text(16, r[3] + 22, "Tree.rec and Tree.rec_1: one motive per member.", 12, "muted")
    s.h = r[3] + 34
    s.save("nested.svg")


def fig_decl_table():
    s = Svg(470, 330, "infer of a constant: look it up",
            "two is a constant, a name. Its type is in its declaration: find_decl "
            "finds the row of two in the table of declarations, and infer reads "
            "the type, Nat. The value is for whnf; an axiom has none.")
    s.text(16, 20, "infer( two ) = ?", 13, weight="bold")
    hr = s.chip(46, 34, ["two"], 13, "head", w=60)
    s.text(hr[1] + 10, 54, "a constant: only a name", 11.5, "muted")
    cols = [("kind", 70), ("name", 48), ("type", 160), ("value", 160)]
    rows = [("axiom", "k", "List Nat → List Nat", "(none)", "chip"),
            ("theorem", "t", "L = [1, 1, 2, 2]", "rfl", "chip"),
            ("def", "two", "Nat", "succ (succ zero)", "new")]
    ty = hr[3] + 44
    s.arrow([(46, hr[3]), (46, ty - 2)])
    s.text(56, hr[3] + 26, "find_decl(two): its row in the table", 11.5, "muted")
    x0, rh = 16, 30
    x = x0
    for name, w in cols:
        s.text(x + 8, ty + 19, name, 11.5, "muted")
        x += w
    y = ty + rh
    cx_type = None
    for kind, name, typ, val, cls in rows:
        x = x0
        for (col, w), v in zip(cols, [kind, name, typ, val]):
            s.add(f'<rect x="{x}" y="{y}" width="{w}" height="{rh}" class="{cls}"/>')
            tc = "t-blue" if col == "type" and cls == "new" else ("muted" if v == "(none)" else "")
            s.text(x + 8, y + 20, v, 12, tc)
            if col == "type":
                cx_type = x + w / 2
            x += w
        y += rh
    rr = s.chip(cx_type, y + 40, ["Nat"], 13, "res", w=60)
    s.arrow([(cx_type, y), (cx_type, rr[2] - 2)], cls="ok", marker="a-ok")
    s.text(cx_type + 8, y + 24, "infer reads the type", 11.5, "t-green")
    s.text(16, rr[3] + 26, "type: what infer reads.  value: what whnf unfolds", 12, "muted")
    s.text(16, rr[3] + 43, "(delta, §7). An axiom has no value: whnf stops at it.", 12, "muted")
    s.h = rr[3] + 56
    s.save("decl-table.svg")


def fig_loose():
    s = Svg(470, 330, "A loose bvar",
            "In fun (a : Nat) => Nat.succ #0, #0 is the a of the box around it, of "
            "type Nat. infer looks at the body on its own; there #0 has no box "
            "around it, so infer cannot tell which variable it is or its type.")
    s.text(16, 20, "infer( fun (a : Nat) => Nat.succ #0 )", 13, weight="bold")
    scope_line(s, 16, 52, [("fun (", ""), ("a", "t-purple"), (" : Nat) =>", "")])
    s.add('<rect x="16" y="62" width="300" height="50" rx="8" class="bindB" fill-opacity="0.5"/>')
    s.text(308, 78, "a's scope", 11, "t-purple", "end")
    scope_line(s, 32, 98, [("Nat.succ ", ""), ("#0", "bindB", True)])
    s.text(330, 84, "#0: this box's a,", 11.5, "muted")
    s.text(330, 99, "and a : Nat", 11.5, "muted")
    s.arrow([(40, 120), (40, 168)])
    s.text(52, 140, "infer works one subterm at a time:", 12)
    s.text(52, 156, "it needs infer(body), with the body on its own", 12, "muted")
    scope_line(s, 32, 204, [("Nat.succ ", ""), ("#0", "same", True)])
    s.text(152, 192, "#0: which binder? none around it.", 11.5, "t-red")
    s.text(152, 207, "Its type? It was on the binder.", 11.5, "t-red")
    y = 246
    s.text(16, y, "infer( Nat.succ #0 ):", 12.5, weight="bold")
    s.text(32, y + 20, "Nat.succ : Nat → Nat   ✓", 12)
    s.text(32, y + 38, "infer(#0) = ?          ✗ stuck", 12, "t-red")
    s.h = y + 54
    s.save("loose.svg")


def walk_panel(s, y, rows, ctx_title):
    """Rows of (term parts, action, context entries); the term on the left,
    the context on the right, an arrow with the action between rows."""
    s.text(16, y, "looking at", 11.5, "muted")
    s.text(300, y, ctx_title, 11.5, "muted")
    y += 24
    marks = []
    for i, (lines, action, ctx) in enumerate(rows):
        for j, parts in enumerate(lines):
            scope_line(s, 16, y + j * 18, parts)
        ry = y - 14
        rects = []
        for k, (entry, cls) in enumerate(ctx):
            rects.append(s.chip(300 + 77, ry + k * 32, [entry], 12.5, cls, w=154))
        marks.append((y, rects))
        h = max(len(lines) * 18, len(ctx) * 32) + 8
        if action is not None:
            if action:
                s.arrow([(28, y + h - 12), (28, y + h + 22)])
                s.text(40, y + h + 9, action, 12)
            y += h + 48
        else:
            y += h
    return y, marks


def fig_way1():
    s = Svg(470, 520, "Way 1: keep the numbers",
            "Going down id's value with a stack of binder types. At the body, #0 "
            "is entry 0, a : #0. But that #0 was written at a's binder, where α is "
            "the nearest binder; at the body, a's binder is nearer, so the same α "
            "is #1. Every type read from the stack must be shifted.")
    s.text(16, 20, "Way 1: a stack of binder types, #n = entry n", 13, weight="bold")
    y, marks = walk_panel(s, 44, [
        ([[("fun {", ""), ("α", "t-orange"), (" : Sort u} =>", "")],
          [("  fun (a : ", ""), ("#0", "t-orange"), (") => ", ""), ("#0", "t-purple")]],
         "push α's type", []),
        ([[("fun (a : ", ""), ("#0", "t-orange"), (") => ", ""), ("#0", "t-purple")]],
         "push a's type", [("α : Sort u", "bindA")]),
        ([[("#0", "t-purple")]], None, [("a : #0", "bindB"), ("α : Sort u", "bindA")]),
    ], "stack, top first")
    ty, rects = marks[2]
    a_entry = rects[0]
    s.arrow([(40, ty - 4), (a_entry[0] - 4, (a_entry[2] + a_entry[3]) / 2)], cls="ok", marker="a-ok")
    s.text(60, ty + 16, "#0 is entry 0: a : #0. So a : #0?", 11.5, "t-green")
    # why that #0 has to become #1
    y += 18
    s.text(16, y, "No: that #0 was written at a's binder. Read here it is #1.", 12.5, weight="bold")
    y += 14
    scope_line(s, 16, y + 18, [("fun {", ""), ("α", "t-orange"), (" : Sort u} =>", "")])
    s.add(f'<rect x="16" y="{y + 28}" width="438" height="128" rx="8" class="bindA" fill-opacity="0.35"/>')
    s.text(446, y + 44, "α's scope", 11, "t-orange", "end")
    r0 = scope_line(s, 32, y + 62, [("fun (a : ", ""), ("#0", "bindA", True), (") =>", "")])[0]
    s.add(f'<rect x="32" y="{y + 76}" width="406" height="68" rx="8" class="bindB" fill-opacity="0.5"/>')
    s.text(430, y + 92, "a's scope", 11, "t-purple", "end")
    r1 = scope_line(s, 48, y + 124, [("the body: ", "muted"), ("#1", "bindA", True)])[0]
    s.text(r0[1] + 50, y + 56, "here α is the nearest binder: #0", 11.5, "muted")
    s.text(r1[1] + 12, y + 118, "here a's binder is nearer:", 11.5, "muted")
    s.text(r1[1] + 12, y + 133, "the same α is #1", 11.5, "muted")
    # the change itself
    s.add(f'<path d="M{(r0[0] + r0[1]) / 2:.1f},{r0[3]:.1f} C{(r0[0] + r0[1]) / 2:.1f},{r0[3] + 30:.1f} '
          f'{(r1[0] + r1[1]) / 2:.1f},{r1[2] - 30:.1f} {(r1[0] + r1[1]) / 2:.1f},{r1[2] - 2:.1f}" '
          f'class="arc" stroke-width="2.4" marker-end="url(#a-arc)"/>')
    s.text((r0[0] + r1[1]) / 2 + 24, y + 104, "+1", 14, "t-orange", weight="bold")
    y += 184
    s.text(16, y, "Every type read from the stack must be shifted by its depth.", 12, "muted")
    s.text(16, y + 17, "Miss one shift, and #0 names a instead of α:", 12, "t-red")
    s.text(16, y + 34, "no error, just a wrong answer.", 12, "t-red")
    s.h = y + 46
    s.save("way1.svg")


def fig_way2():
    s = Svg(470, 400, "Way 2: give the variable a name",
            "Going down id's value, the #0 of each binder becomes a name as the "
            "binder is passed: first α, then a. Their types go in the local context. "
            "At the body, a is looked up: α. Nothing is shifted.")
    s.text(16, 20, "Way 2: each #0 becomes a name on the way in", 13, weight="bold")
    y, marks = walk_panel(s, 44, [
        ([[("fun {", ""), ("α", "t-orange"), (" : Sort u} =>", "")],
          [("  fun (a : ", ""), ("#0", "t-orange"), (") => ", ""), ("#0", "t-purple")]],
         "", []),
        ([[("fun (a : ", ""), ("α", "t-orange"), (") => ", ""), ("#0", "t-purple")]],
         "", [("α : Sort u", "bindA")]),
        ([[("a", "t-purple")]], None, [("α : Sort u", "bindA"), ("a : α", "bindB")]),
    ], "local context")
    cw = CW * 13
    y1, y2, y3 = marks[0][0] + 18, marks[1][0], marks[2][0]
    # row 1's #0 (in a's type) becomes the name α in row 2
    x_from = 16 + 11 * cw + cw
    x_to = 16 + 9 * cw + cw / 2
    s.add(f'<rect x="{16 + 11 * cw - 2:.1f}" y="{y1 - 15:.1f}" width="{2 * cw + 4:.1f}" height="20" rx="4" class="box"/>')
    s.add(f'<rect x="{16 + 9 * cw - 3:.1f}" y="{y2 - 15:.1f}" width="{cw + 6:.1f}" height="20" rx="4" class="box"/>')
    s.arrow([(x_from, y1 + 6), (x_from, y1 + 26), (x_to, y2 - 36), (x_to, y2 - 17)], cls="arc", marker="a-arc")
    s.text(x_from + 16, y1 + 30, "#0 becomes the name α", 12.5, "t-orange", weight="bold")
    # row 2's #0 (the body) becomes the name a in row 3
    x_from2 = 16 + 15 * cw + cw
    x_to2 = 16 + cw / 2
    s.add(f'<rect x="{16 + 15 * cw - 2:.1f}" y="{y2 - 15:.1f}" width="{2 * cw + 4:.1f}" height="20" rx="4" class="box"/>')
    s.add(f'<path d="M{x_from2:.1f},{y2 + 6:.1f} C{x_from2:.1f},{y2 + 40:.1f} {x_to2:.1f},{y3 - 50:.1f} '
          f'{x_to2:.1f},{y3 - 17:.1f}" class="arcB" marker-end="url(#a-arcB)"/>')
    s.text(x_from2 + 16, y2 + 34, "#0 becomes the name a", 12.5, "t-purple", weight="bold")
    ty, rects = marks[2]
    a_entry = rects[1]
    s.arrow([(30, ty - 4), (a_entry[0] - 4, (a_entry[2] + a_entry[3]) / 2)], cls="ok", marker="a-ok")
    s.text(60, ty + 34, "look up a: its type is α", 11.5, "t-green")
    y += 16
    s.text(16, y, "Each name's type goes in the local context as it is made.", 12, "muted")
    s.text(16, y + 17, "No counting: a stays a at every depth, and so does α.", 12, "muted")
    s.h = y + 30
    s.save("way2.svg")


def fig_way1_fixed():
    s = Svg(470, 470, "Way 1, fixed",
            "Way 1 works if, each time the walk goes under a binder, every entry "
            "of the stack has its bvars raised by 1, and lowered by 1 when it comes "
            "back out. Then #n is entry n, as written: a : #1, and #1 is α.")
    s.text(16, 20, "Way 1, fixed: shift the whole stack at every binder", 13, weight="bold")
    y, marks = walk_panel(s, 44, [
        ([[("fun {", ""), ("α", "t-orange"), (" : Sort u} =>", "")],
          [("  fun (a : ", ""), ("#0", "t-orange"), (") => ", ""), ("#0", "t-purple")]],
         "push Sort u; +1 in every entry", []),
        ([[("fun (a : ", ""), ("#0", "t-orange"), (") => ", ""), ("#0", "t-purple")]],
         "push a : #0; +1 in every entry", [("α : Sort u", "bindA")]),
        ([[("#0", "t-purple")]], None, [("a : #1", "new"), ("α : Sort u", "bindA")]),
    ], "stack, top first")
    ty, rects = marks[2]
    a_entry, al_entry = rects
    s.text(a_entry[0], a_entry[2] - 22, "pushed as a : #0,", 11.5, "t-orange")
    s.text(a_entry[0], a_entry[2] - 7, "then +1: a : #1", 11.5, "t-orange", weight="bold")
    s.arrow([(40, ty - 4), (a_entry[0] - 4, (a_entry[2] + a_entry[3]) / 2)], cls="ok", marker="a-ok")
    s.text(60, ty + 16, "#0: entry 0, a : #1", 11.5, "t-green")
    s.arrow([(a_entry[1], (a_entry[2] + a_entry[3]) / 2), (a_entry[1] + 10, (a_entry[2] + a_entry[3]) / 2),
             (a_entry[1] + 10, (al_entry[2] + al_entry[3]) / 2), (al_entry[1] + 2, (al_entry[2] + al_entry[3]) / 2)],
            cls="ok", marker="a-ok")
    s.text(al_entry[0], al_entry[3] + 18, "#1: entry 1, α ✓", 11.5, "t-green")
    y += 40
    s.text(16, y, "Coming back out of a binder: pop, and −1 in every entry.", 12)
    s.text(16, y + 22, "Then #n is entry n with no counting at lookup. It works;", 12, "muted")
    s.text(16, y + 39, "the price is that every binder, in and out, rewrites the", 12, "muted")
    s.text(16, y + 56, "whole stack, and a type taken out of it must be shifted", 12, "muted")
    s.text(16, y + 73, "again wherever it is carried.", 12, "muted")
    s.h = y + 86
    s.save("way1-fixed.svg")


def brace(s, x0, x1, y, label, cls, line=0):
    """A bracket under x0..x1 at y, with a label under it, from its left end;
    line 1 puts the label one line lower."""
    s.add(f'<path d="M{x0:.1f},{y:.1f} L{x0:.1f},{y + 5:.1f} L{x1:.1f},{y + 5:.1f} L{x1:.1f},{y:.1f}" '
          f'class="{cls}"/>')
    if line:
        s.add(f'<line x1="{x0:.1f}" y1="{y + 5:.1f}" x2="{x0:.1f}" y2="{y + 22:.1f}" class="{cls}"/>')
    s.text(x0, y + 19 + 15 * line, label, 11, "t-orange" if cls == "arc" else "t-purple")


def fig_infer_lambda():
    s = Svg(470, 720, "infer_lambda, step by step",
            "The code of infer_lambda, numbered, and the loop run on id's value. "
            "Each pass takes the binder's type with binding_domain and the rest "
            "with binding_body; the type becomes a free variable in the context. "
            "At the end the body is instantiated, inferred, and wrapped back in "
            "Pis.")
    s.text(16, 20, "infer_lambda, on id's value", 13, weight="bold")
    code = ["Idx infer_lambda(Idx e) {",
            "  std::vector<Idx> xs;  // FVars, outermost first",
            "  while (x_.kind(e) == ExprKind::Lam) {",
            "    Idx d = instantiate(x_.binding_domain(e), xs);",
            "    xs.push_back(x_.push_local(d));",
            "    e = x_.binding_body(e);",
            "  }",
            "  Idx b = instantiate(e, xs);",
            "  return x_.mk_pi(xs, infer(b));",
            "}"]
    marks = {2: 1, 3: 2, 4: 3, 5: 4, 7: 5, 8: 6}
    y = 34
    s.add(f'<rect x="16" y="{y}" width="438" height="{len(code) * 16 + 14}" rx="6" class="chip"/>')
    for i, line in enumerate(code):
        s.text(44, y + 20 + i * 16, line, 11, "")
        if i in marks:
            s.badge(30, y + 16 + i * 16, marks[i])
    y += len(code) * 16 + 40
    cw = CW * 13

    def term(y, parts, dom, body):
        xs = []
        x = 16
        for t, c in parts:
            xs.append((x, x + len(t) * cw))
            x += len(t) * cw
        scope_line(s, 16, y, parts)
        brace(s, xs[dom][0], xs[dom][1], y + 6, "binding_domain(e)", "arc", line=1)
        brace(s, xs[body][0], xs[-1][1], y + 6, "binding_body(e)", "arcB")

    # pass 1
    s.badge(26, y - 10, 1)
    s.text(42, y - 6, "pass 1: e is a Lam", 12, "muted")
    term(y + 16, [("fun {α : ", ""), ("Sort u", "t-orange"), ("} => ", ""),
                  ("fun (a : #0) => #0", "t-purple")], 1, 3)
    y += 74
    s.badge(26, y + 6, 2)
    s.text(42, y + 10, "d = Sort u    (no bvar in it: nothing to put in)", 12)
    s.badge(26, y + 28, 3)
    s.text(42, y + 32, "xs = [α]      context: α : Sort u", 12)
    s.badge(26, y + 50, 4)
    s.text(42, y + 54, "e = the body", 12)
    y += 84
    # pass 2
    s.badge(26, y - 10, 1)
    s.text(42, y - 6, "pass 2: e is a Lam", 12, "muted")
    term(y + 16, [("fun (a : ", ""), ("#0", "t-orange"), (") => ", ""), ("#0", "t-purple")], 1, 3)
    y += 74
    s.badge(26, y + 6, 2)
    s.text(42, y + 10, "d = instantiate(#0, [α]) = α", 12)
    s.badge(26, y + 28, 3)
    s.text(42, y + 32, "xs = [α, a]   context: α : Sort u, a : α", 12)
    s.badge(26, y + 50, 4)
    s.text(42, y + 54, "e = #0", 12)
    y += 84
    s.badge(26, y - 10, 1)
    s.text(42, y - 6, "e = #0 is not a Lam: the loop stops", 12, "muted")
    y += 14
    s.badge(26, y + 6, 5)
    s.text(42, y + 10, "b = instantiate(#0, [α, a]) = a", 12)
    s.badge(26, y + 30, 6)
    s.text(42, y + 34, "infer(a) = α, looked up in the context", 12)
    s.text(42, y + 52, "mk_pi([α, a], α): abstract α and a, wrap in Pis", 12)
    r = s.chip(16 + 150, y + 66, ["{α : Sort u} → (a : α) → α"], 13, "res", w=300)
    s.text(16, r[3] + 22, "id's declared type: id checks.", 12, "t-green")
    s.h = r[3] + 34
    s.save("infer-lambda.svg")


def fig_map():
    s = Svg(470, 640, "The map",
            "One question, is this proof right, split into the kernel's parts: "
            "infer, case by case (§2 to §6), whnf (§7) and def eq (§8); checking "
            "a declaration and a file (§9); then data: declaring inductive types, "
            "using them, computing with them (§10 to §12), and three special "
            "cases (§13 to §15).")
    root = s.chip(235, 10, ["Is this proof right?", "theorem t : T := v"], 13, "head", w=300)
    q1 = s.chip(235, root[3] + 26, ["§1  infer(v) ≡ T ?"], 13, "chip", w=220)
    s.arrow([(235, root[3]), (235, q1[2] - 2)])
    y2 = q1[3] + 34
    inf = s.chip(95, y2, ["infer"], 13, "pi", w=150)
    wh = s.chip(262, y2, ["whnf  §7"], 13, "chip", w=112)
    de = s.chip(392, y2, ["def eq  §8"], 13, "chip", w=112)
    for b in (inf, wh, de):
        cx = (b[0] + b[1]) / 2
        s.add(f'<path d="M235,{q1[3]:.1f} L235,{q1[3] + 14:.1f} L{cx:.1f},{q1[3] + 14:.1f} '
              f'L{cx:.1f},{b[2] - 2:.1f}" class="line" marker-end="url(#a-line)"/>')
    cases = [("§2  what a term is", "chip"), ("§3  Const", "chip"), ("§4  Lam, under a binder", "chip"),
             ("§5  App", "chip"), ("§6  Sort, Pi", "chip")]
    y = inf[3] + 16
    rs = []
    for lab, cls in cases:
        r = s.chip(130, y, [lab], 12, cls, w=180)
        rs.append(r)
        s.add(f'<path d="M26,{inf[3]:.1f} L26,{(r[2] + r[3]) / 2:.1f} L{r[0]:.1f},{(r[2] + r[3]) / 2:.1f}" '
              f'class="edge"/>')
        y = r[3] + 10
    s.text(30 - 6, inf[3] + 12, "", 11)
    app = rs[3]
    # App needs whnf (to see a Pi) and def eq (to compare types)
    s.add(f'<path d="M{app[1]:.1f},{(app[2] + app[3]) / 2:.1f} L{(wh[0] + wh[1]) / 2:.1f},'
          f'{(app[2] + app[3]) / 2:.1f} L{(wh[0] + wh[1]) / 2:.1f},{wh[3] + 2:.1f}" class="line" '
          f'stroke-dasharray="4 3" marker-end="url(#a-line)"/>')
    s.add(f'<path d="M{app[1]:.1f},{(app[2] + app[3]) / 2 + 6:.1f} L{(de[0] + de[1]) / 2:.1f},'
          f'{(app[2] + app[3]) / 2 + 6:.1f} L{(de[0] + de[1]) / 2:.1f},{de[3] + 2:.1f}" class="line" '
          f'stroke-dasharray="4 3" marker-end="url(#a-line)"/>')
    s.text((wh[0] + wh[1]) / 2 + 6, wh[3] + 34, "to see a Pi", 11, "muted")
    s.text((de[0] + de[1]) / 2 + 6, de[3] + 64, "to compare", 11, "muted")
    s.text((de[0] + de[1]) / 2 + 6, de[3] + 78, "types", 11, "muted")
    s.arrow([(de[0], (de[2] + de[3]) / 2), (wh[1] + 2, (wh[2] + wh[3]) / 2)])
    s.text((wh[1] + de[0]) / 2, wh[2] - 6, "uses", 11, "muted", "middle")
    y = rs[-1][3] + 30
    d9 = s.chip(235, y, ["§9  check a declaration, then a file"], 13, "res", w=420)
    s.arrow([(130, rs[-1][3]), (130, d9[2] - 2)])
    y = d9[3] + 26
    s.text(16, y, "So far, a language of functions and axioms.", 12, "muted")
    s.text(16, y + 16, "Where does data come from? Nat, List, Eq:", 12, "muted")
    y += 30
    parts = [("§10  declare", "inductive types"), ("§11  use", "recursors"), ("§12  compute", "iota")]
    xs = [88, 235, 382]
    prev = None
    for (a, b), cx in zip(parts, xs):
        r = s.chip(cx, y, [a, b], 12.5, "pi", w=134)
        if prev:
            s.arrow([(prev[1], (r[2] + r[3]) / 2), (r[0] - 2, (r[2] + r[3]) / 2)])
        prev = r
    y = prev[3] + 22
    s.text(16, y, "Special cases, in the same frame:", 12, "muted")
    y += 10
    for a, cx in zip(["§13  Quot", "§14  literals", "§15  nested"], xs):
        r = s.chip(cx, y, [a], 12.5, "chip", w=134)
    s.h = r[3] + 12
    s.save("map.svg")


def fig_bad():
    s = Svg(470, 330, "Without positivity, a proof of False",
            "If Bad were accepted: f takes a Bad apart and applies what it finds "
            "to the same Bad. f fits Bad.mk's field, so Bad.mk f is a Bad, and f "
            "applied to it has type False.")
    s.text(16, 20, "inductive Bad | mk : (Bad → False) → Bad", 13, weight="bold")
    s.text(16, 38, "(if the kernel let it through)", 11.5, "muted")
    r1 = s.chip(16 + 110, 54, ["f : Bad → False"], 13, "chip", w=220)
    s.text(r1[1] + 10, 68, "takes a Bad apart:", 11.5, "muted")
    s.text(r1[1] + 10, 83, ".mk g => g b", 11.5, "muted")
    s.arrow([(40, r1[3]), (40, r1[3] + 40)])
    s.text(52, r1[3] + 18, "f has the type of mk's field, Bad → False,", 12)
    s.text(52, r1[3] + 34, "so it fits:", 12, "muted")
    r2 = s.chip(16 + 110, r1[3] + 48, ["Bad.mk f : Bad"], 13, "chip", w=220)
    s.arrow([(40, r2[3]), (40, r2[3] + 34)])
    s.text(52, r2[3] + 22, "apply f to it", 12)
    r3 = rich_chip(s, 16, r2[3] + 42, [("f (Bad.mk f) : False", "t-red")], "same", 13, w=220)
    s.text(r3[1] + 10, r3[2] + 20, "✗ a proof of False", 12.5, "t-red", weight="bold")
    s.text(16, r3[3] + 26, "It never even computes to anything: f (mk f) unfolds to", 12, "muted")
    s.text(16, r3[3] + 43, "f (mk f) again. Positivity stops it at the declaration.", 12, "muted")
    s.h = r3[3] + 56
    s.save("bad.svg")


def family_row(s, y, boxes, empty=()):
    """A row of boxes, one per type of a family; returns their rects."""
    rs = []
    x = 16
    for b in boxes:
        w = max(len(b) * CW * 12.5 + 16, 78)
        cls = "same" if b in empty else ("res" if b != "…" else "same")
        rs.append(s.chip(x + w / 2, y, [b], 12.5, cls, w=w))
        x += w + 14
    return rs


def fig_families():
    s = Svg(470, 560, "Parameters and indices",
            "List Bool is one type. Vec Bool is a family, one type per length: nil "
            "builds in Vec Bool 0, cons goes from n to n+1. Eq 2 is a family, one "
            "type per b: refl builds only in Eq 2 2, the others are empty.")
    # List: one type
    s.text(16, 20, "List Bool: no index, one type", 13, weight="bold")
    box = s.chip(200, 60, ["List Bool"], 13, "res", w=120)
    nil = s.chip(60, 60, ["nil"], 12.5, "head", w=50)
    s.arrow([(nil[1], 73), (box[0] - 2, 73)])
    s.add(f'<path d="M{box[1]:.1f},73 C{box[1] + 40:.1f},73 {box[1] + 40:.1f},40 {(box[0] + box[1]) / 2 + 30:.1f},'
          f'40 L{(box[0] + box[1]) / 2 + 10:.1f},40 L{(box[0] + box[1]) / 2 + 10:.1f},{box[2] - 2:.1f}" '
          f'class="line" marker-end="url(#a-line)"/>')
    s.text(box[1] + 44, 62, "cons: from a List Bool", 11.5, "muted")
    s.text(box[1] + 44, 77, "to a List Bool", 11.5, "muted")
    # Vec: a family by length
    y = 128
    s.text(16, y, "Vec Bool n: n is an index, a family of types", 13, weight="bold")
    rs = family_row(s, y + 66, ["Vec Bool 0", "Vec Bool 1", "Vec Bool 2", "…"])
    nil = s.chip((rs[0][0] + rs[0][1]) / 2, y + 12, ["nil"], 12.5, "head", w=50)
    s.arrow([((nil[0] + nil[1]) / 2, nil[3]), ((nil[0] + nil[1]) / 2, rs[0][2] - 2)])
    for a, b in zip(rs, rs[1:]):
        x0, x1 = (a[0] + a[1]) / 2 + 10, (b[0] + b[1]) / 2 - 10
        yb = a[3]
        s.add(f'<path d="M{x0:.1f},{yb:.1f} C{x0:.1f},{yb + 30:.1f} {x1:.1f},{yb + 30:.1f} {x1:.1f},{yb + 2:.1f}" '
              f'class="arc" marker-end="url(#a-arc)"/>')
        s.text((x0 + x1) / 2, yb + 34, "cons", 11.5, "t-orange", "middle")
    s.text(16, rs[0][3] + 56, "Each constructor says which member it builds: nil, length 0;", 11.5, "muted")
    s.text(16, rs[0][3] + 71, "cons b v, one more than v.", 11.5, "muted")
    # Eq: a family by its right side
    y = rs[0][3] + 108
    s.text(16, y, "Eq 2 b, that is 2 = b: b is an index", 13, weight="bold")
    s.add(f'<text x="16" y="{y + 18}" font-size="11.5" xml:space="preserve"><tspan class="muted">the parameter </tspan>'
          f'<tspan class="t-blue">a := 2</tspan><tspan class="muted"> is fixed for the whole family; refl : Eq a a</tspan></text>')
    rs = family_row(s, y + 66, ["2 = 0", "2 = 1", "2 = 2", "2 = 3", "…"], empty=("2 = 0", "2 = 1", "2 = 3"))
    hit = rs[2]
    refl = s.chip((hit[0] + hit[1]) / 2, y + 28, ["refl"], 12.5, "head", w=56)
    s.arrow([((refl[0] + refl[1]) / 2, refl[3]), ((refl[0] + refl[1]) / 2, hit[2] - 2)])
    s.text(refl[1] + 8, y + 46, "builds only where b ≡ a", 11.5, "t-orange")
    for r in (rs[0], rs[1], rs[3]):
        s.text((r[0] + r[1]) / 2, r[3] + 16, "empty", 11, "muted", "middle")
    s.text((hit[0] + hit[1]) / 2, hit[3] + 16, "one value", 11, "t-green", "middle")
    s.text(16, hit[3] + 48, "So 2 = 2 has a proof, refl, and 2 = 3 has none: no", 12, "muted")
    s.text(16, hit[3] + 65, "constructor builds a value of that type.", 12, "muted")
    s.h = hit[3] + 78
    s.save("families.svg")


def fig_params_check():
    s = Svg(470, 560, "Checking numParams",
            "Vec with numParams = 1. 1: the type's first binder is the parameter. "
            "2: each constructor starts with it and returns it unchanged. 3: a field "
            "that uses Vec passes it unchanged. Below, A returns it changed and B "
            "passes it changed: both rejected.")
    size = 12.5
    s.text(16, 20, "numParams = 1, from the export. The kernel checks it:", 13, weight="bold")
    y = 54
    s.badge(26, y - 5, 1)
    s.text(42, y, "the type: 1 parameter, then the indices", 12, "muted")
    y += 34
    r0 = scope_line(s, 32, y, [("Vec : ", ""), ("(α : Type)", "pi", True), ("→ Nat → Type", "")], size)[0]
    s.text((r0[0] + r0[1]) / 2, y + 24, "parameter", 11, "t-blue", "middle")
    s.text(r0[1] + 4 + 2.5 * CW * size, y + 24, "index", 11, "t-orange", "middle")
    y += 52
    s.badge(26, y - 5, 2)
    s.text(42, y, "each constructor starts with it, and returns it unchanged", 12, "muted")
    y += 34
    scope_line(s, 32, y, [("nil  : ", ""), ("{α : Type}", "pi", True), ("→ Vec ", ""), ("α", "pi", True),
                          ("0", "t-grey")], size)
    y += 36
    scope_line(s, 32, y, [("cons : ", ""), ("{α : Type}", "pi", True), ("→ ", ""), ("{n : Nat} → (a : α)", "t-grey"),
                          (" →", "")], size)
    y += 34
    r = scope_line(s, 32, y, [("       (v : Vec ", ""), ("α", "res", True), ("n", "t-grey"), (") → Vec ", ""),
                              ("α", "pi", True), ("(n+1)", "t-grey")], size)
    s.text(r[0][0] - 6, y + 24, "3", 11, "t-green", weight="bold")
    s.badge(26, y + 44, 3)
    s.text(42, y + 49, "a field that uses Vec passes it on unchanged (green)", 12, "muted")
    s.text(16, y + 72, "Grey: not looked at (fields that do not use Vec, the indices).", 11.5, "muted")
    y += 110
    s.add(f'<line x1="16" y1="{y - 22}" x2="454" y2="{y - 22}" class="rule"/>')
    s.text(16, y, "Rejected:", 12.5, weight="bold")
    y += 34
    scope_line(s, 32, y, [("A (n : Nat) | mk : A ", ""), ("(n + 1)", "badc", True)], size)
    s.text(48, y + 26, "✗ 2: mk returns A (n + 1), not A n", 12, "t-red")
    y += 64
    scope_line(s, 32, y, [("B (α : Type) | mk : B ", ""), ("(List α)", "badc", True), ("→ B α", "")], size)
    s.text(48, y + 26, "✗ 3: a field uses B (List α), not B α", 12, "t-red")
    s.h = y + 40
    s.save("params-check.svg")


def params_legend(s, y):
    rows = [("pi", "looked at, passes: starts with it, or returns it there"),
            ("res", "looked at, passes: a field using the type passes it on"),
            ("badc", "looked at, fails: the count stops here"),
            (None, "grey text: not looked at")]
    for cls, text in rows:
        if cls:
            s.add(f'<rect x="16" y="{y - 11}" width="22" height="14" rx="3" class="{cls}"/>')
            s.text(46, y, text, 11.5, "muted")
        else:
            s.text(16, y, "abc", 11.5, "t-grey")
            s.text(46, y, text, 11.5, "muted")
        y += 18
    return y


def params_blocks(s, y, blocks):
    for head, n, lines, notes in blocks:
        s.text(16, y, "inductive " + head, 12.5, weight="bold")
        s.text(454, y, f"numParams = {n}", 12.5, "t-red" if n == "0" else "t-blue", "end", weight="bold")
        y += 34
        for parts in lines:
            scope_line(s, 40, y, parts, 12.5)
            y += 36
        for note, cls in notes:
            s.text(40, y - 10, note, 11.5, cls)
            y += 16
        y += 18
    return y


def fig_params_examples():
    s = Svg(470, 660, "How many parameters",
            "Four declarations with their indices after the colon, each place checked "
            "against the constructor's binder from the same place. Blue and green: "
            "looked at, and passing. Red: looked at, and the count stops. Grey: not "
            "looked at. C: 1. D: 0. E: 0. F: 1.")
    s.text(16, 20, "Which places can be parameters?", 13, weight="bold")
    y = params_legend(s, 42)
    y = params_blocks(s, y + 24, [
        ("C : Type → Type", "1", [
            [("nil  : ", ""), ("{α}", "pi", True), ("→ C ", ""), ("α", "pi", True)],
            [("cons : ", ""), ("{α}", "pi", True), ("→ ", ""), ("α", "t-grey"), (" → C ", ""), ("α", "res", True),
             ("→ C ", ""), ("α", "pi", True)]],
         [("the field α does not use C: not looked at", "t-grey"),
          ("the field C α does: it passes α on", "t-green")]),
        ("D : Nat → Prop", "0", [
            [("mk : ", ""), ("(x : Nat)", "badc", True), ("→ ", ""), ("(y : Nat)", "t-grey"), (" → D ", ""),
             ("y", "badc", True)]],
         [("mk's first binder is x, but it returns y", "t-red")]),
        ("E : Nat → Prop", "0", [
            [("a : ", ""), ("(y : Nat)", "pi", True), ("→ E ", ""), ("y", "pi", True)],
            [("b : E ", ""), ("0", "badc", True)]],
         [("b returns 0, not a binder", "t-red")]),
        ("F : Nat → Nat → Prop", "1", [
            [("mk : ", ""), ("(x : Nat)", "pi", True), ("→ F ", ""), ("x", "pi", True), ("0", "badc", True)]],
         [("x passes; 0 stops the count", "t-red")]),
    ])
    s.h = y
    s.save("params-examples.svg")


def fig_params_harder():
    s = Svg(470, 720, "Harder cases",
            "G: the start and the end pass, but a field uses G (List α). H: Lean "
            "binds β before α, so mk's first binder is β, and the first place "
            "returns α. H2 writes the binders in order: 2. K: nat returns Nat. W: a "
            "function field passes α on. When α cannot be a parameter it becomes a "
            "field, and the type must go up to Type 1.")
    s.text(16, 20, "Harder cases: the middle is looked at too", 13, weight="bold")
    y = params_legend(s, 42)
    s.text(16, y + 4, "When α is not a parameter, it is a field that holds a type,", 11.5, "muted")
    s.text(16, y + 20, "so the type must live in Type 1 (What a field may hold).", 11.5, "muted")
    y = params_blocks(s, y + 52, [
        ("G : Type → Type 1", "0", [
            [("mk : ", ""), ("{α}", "pi", True), ("→ G ", ""), ("(List α)", "badc", True), ("→ G ", ""),
             ("α", "pi", True)]],
         [("start and end pass; the field uses G (List α)", "t-red")]),
        ("H : Type → Type → Type 1", "0", [
            [("mk : ", ""), ("{β α}", "badc", True), ("→ ", ""), ("β", "t-grey"), (" → H ", ""), ("α", "badc", True),
             ("β", "t-grey")]],
         [("Lean binds β first: the first place returns α", "t-red")]),
        ("H2 : Type → Type → Type", "2", [
            [("mk : ", ""), ("{α β}", "pi", True), ("→ ", ""), ("β", "t-grey"), (" → H2 ", ""), ("α", "pi", True),
             ("β", "pi", True)]],
         [("the same, with the binders in order", "t-blue")]),
        ("K : Type → Type 1", "0", [
            [("any : ", ""), ("{α}", "pi", True), ("→ K ", ""), ("α", "pi", True)],
            [("nat : K ", ""), ("Nat", "badc", True)]],
         [("nat returns Nat", "t-red")]),
        ("W : Type → Type", "1", [
            [("leaf : ", ""), ("{α}", "pi", True), ("→ W ", ""), ("α", "pi", True)],
            [("node : ", ""), ("{α}", "pi", True), ("→ (", ""), ("Nat →", "t-grey"), (" W ", ""), ("α", "res", True),
             (") → W ", ""), ("α", "pi", True)]],
         [("a function field still passes α on unchanged", "t-green")]),
    ])
    s.h = y
    s.save("params-harder.svg")


def fig_params_heq():
    s = Svg(470, 620, "HEq: what counts",
            "Two ways of writing refl give one type, and the count is made on that "
            "type: places 1 and 2 pass, 3 fails, so 2 parameters. Two ways of writing "
            "HEq differ: after the colon, Lean counts and finds 2; before the colon, "
            "all four are claimed as parameters, and β fails.")
    size = 12.5
    s.text(16, 20, "HEq: what the count depends on", 13, weight="bold")
    # refl, two ways, one type
    s.text(16, 48, "refl, written two ways:", 12.5, weight="bold")
    a = s.chip(16 + 150, 60, ["refl (a : α) : HEq a a"], size, "chip", w=300)
    b = s.chip(16 + 150, 100, ["refl : {α} → (a : α) → @HEq α a α a"], size, "chip", w=300)
    y = 172
    for r in (a, b):
        s.add(f'<path d="M{r[1]:.1f},{(r[2] + r[3]) / 2:.1f} L{r[1] + 24:.1f},{(r[2] + r[3]) / 2:.1f} '
              f'L{r[1] + 24:.1f},{y - 26:.1f}" class="line"/>')
    s.arrow([(a[1] + 24, y - 26), (a[1] + 24, y - 12), (260, y - 12), (260, y - 4)])
    s.text(16, y - 18, "the same type once elaborated:", 11.5, "muted")
    scope_line(s, 40, y + 18, [("{α}", "pi", True), ("→ ", ""), ("(a : α)", "pi", True), ("→ @HEq ", ""),
                               ("α", "pi", True), ("a", "pi", True), ("α", "badc", True), ("a", "t-grey")], size)
    y += 40
    s.text(40, y + 14, "place 1: α, refl's 1st binder       ✓", 11.5, "t-blue")
    s.text(40, y + 30, "place 2: a, refl's 2nd binder       ✓", 11.5, "t-blue")
    s.text(40, y + 46, "place 3: α again, not a new binder  ✗ stop", 11.5, "t-red")
    s.text(40, y + 62, "place 4: not looked at", 11.5, "t-grey")
    y += 84
    s.text(16, y, "Only refl's type counts, not how refl is written:", 12, "muted")
    s.text(16, y + 16, "the count is 2 either way. (Binder order is part", 12, "muted")
    s.text(16, y + 32, "of the type: {β α} and {α β} differ, H and H2.)", 12, "muted")
    y += 66
    s.add(f'<line x1="16" y1="{y - 22}" x2="454" y2="{y - 22}" class="rule"/>')
    # HEq, two ways, two results
    s.text(16, y, "HEq, written two ways:", 12.5, weight="bold")
    y += 30
    scope_line(s, 16, y, [("HEq : ", ""), ("{α}", "pi", True), ("→ ", ""), ("α", "pi", True),
                          ("→ {β} → β → Prop", "")], size)
    s.text(40, y + 22, "after the colon: Lean counts, and finds 2   ✓", 11.5, "t-blue")
    y += 58
    scope_line(s, 16, y, [("HEq ", ""), ("{α}", "pi", True), ("(a : α)", "pi", True), ("{β}", "badc", True),
                          ("(b : β)", "t-grey"), (" : Prop", "")], size)
    s.text(40, y + 22, "before the colon: all four claimed as parameters;", 11.5, "t-red")
    s.text(40, y + 38, "refl returns α in β's place: error   ✗", 11.5, "t-red")
    y += 64
    s.text(16, y, "The kernel sees neither way of writing: only numParams", 12, "muted")
    s.text(16, y + 16, "from the export, and the types.", 12, "muted")
    s.h = y + 28
    s.save("params-heq.svg")


def fig_mutual_rec():
    s = Svg(470, 640, "How a mutual block's recursors are built",
            "Each type of the block has a colour: A orange, B purple, C green. One "
            "motive per type. One case per constructor of every type: its fields, "
            "an IH for each field whose type is in the block, in that field's "
            "colour, and a result in the constructor's own colour. The recursors "
            "differ only in their last line.")
    col = {"A": "head", "B": "bindB", "C": "res", "-": "chip"}
    tcol = {"A": "t-orange", "B": "t-purple", "C": "t-green"}
    s.text(16, 20, "One colour per type of the block", 13, weight="bold")
    # the block
    y = 34
    x = 16
    for t, ctors in [("A", "a0, a1"), ("B", "b"), ("C", "c, leaf")]:
        r = s.chip(x + 70, y, [f"{t}: {ctors}"], 12, col[t], w=140)
        x += 150
    # parameters, then motives
    y = 80
    s.badge(26, y + 12, 1)
    s.text(42, y + 16, "the parameters, once", 12, "muted")
    s.chip(262, y, ["{α : Type}"], 12, "chip", w=100)
    y += 40
    s.badge(26, y + 12, 2)
    s.text(42, y + 16, "one motive per type", 12, "muted")
    x = 200
    for t, m in [("A", "motive₁"), ("B", "motive₂"), ("C", "motive₃")]:
        s.chip(x + 40, y, [m], 12, col[t], w=80)
        x += 88
    # cases
    y = 174
    s.badge(26, y + 4, 3)
    s.text(42, y + 8, "one case per constructor, of every type", 12, "muted")
    y += 24
    cx = {"name": 36, "fields": 128, "ih": 262, "res": 398}
    s.text(cx["fields"], y + 6, "fields", 11.5, "muted", "middle")
    s.text(cx["ih"], y + 6, "IHs", 11.5, "muted", "middle")
    s.text(cx["res"], y + 6, "result", 11.5, "muted", "middle")
    y += 16
    rows = [("a0", "A", [], [], "motive₁ a0"),
            ("a1", "A", [("x : α", "-"), ("y : B", "B")], [("motive₂ y", "B")], "motive₁ (a1 x y)"),
            ("b", "B", [("x : A", "A"), ("y : C", "C")], [("motive₁ x", "A"), ("motive₃ y", "C")], "motive₂ (b x y)"),
            ("c", "C", [("f : Nat → C", "C")], [("∀ i, motive₃ (f i)", "C")], "motive₃ (c f)"),
            ("leaf", "C", [], [], "motive₃ leaf")]
    for name, own, fields, ihs, res in rows:
        n = max(1, len(fields), len(ihs))
        h = n * 30
        s.text(cx["name"], y + h / 2 + 4, name, 12.5, tcol[own], "middle", weight="bold")
        for i, (f, c) in enumerate(fields):
            s.chip(cx["fields"], y + i * 30, [f], 11, col[c], w=112)
        if not fields:
            s.text(cx["fields"], y + h / 2 + 4, "none", 11.5, "t-grey", "middle")
        for i, (ih, c) in enumerate(ihs):
            s.chip(cx["ih"], y + i * 30, [ih], 11, col[c], w=136)
        if not ihs:
            s.text(cx["ih"], y + h / 2 + 4, "none", 11.5, "t-grey", "middle")
        s.chip(cx["res"], y + (h - 26) / 2, [res], 11, col[own], w=124)
        y += h + 12
        s.add(f'<line x1="16" y1="{y - 6}" x2="454" y2="{y - 6}" class="rule"/>')
    s.text(16, y + 10, "an IH takes the colour of its field's type; a result, the", 11.5, "muted")
    s.text(16, y + 25, "colour of the constructor's own type; α is not in the block", 11.5, "muted")
    s.text(16, y + 40, "(grey): no IH", 11.5, "muted")
    # endings
    y += 62
    s.badge(26, y + 4, 4)
    s.text(42, y + 8, "to 6: only the end differs, the major premise", 12, "muted")
    y += 22
    x = 16
    for t, r, m in [("A", "A.rec", "t : A ⇒ motive₁ t"), ("B", "B.rec", "t : B ⇒ motive₂ t"),
                    ("C", "C.rec", "t : C ⇒ motive₃ t")]:
        s.text(x + 70, y + 10, r, 12, tcol[t], "middle", weight="bold")
        s.chip(x + 70, y + 18, [m], 11, col[t], w=140)
        x += 150
    s.text(16, y + 74, "The indices are left out, to fit.", 11, "muted")
    s.h = y + 86
    s.save("mutual-rec.svg")


fig_infer()
fig_infer_only()
fig_defeq()
fig_whnf()
fig_debruijn()
fig_capture()
fig_node_table()
fig_infer_const()
fig_lparams()
fig_lam_pi()
fig_open_close()
fig_infer_app()
fig_ladder()
fig_normalize()
fig_whnf_id()
fig_whnf_loop()
fig_defeq_steps()
fig_height()
fig_eta()
fig_check_decl()
fig_file_order()
fig_inductive_adds()
fig_params_fields()
fig_mutual()
fig_positivity()
fig_recipe()
fig_minor()
fig_large_elim()
fig_iota()
fig_eta_first()
fig_unit_like()
fig_quot()
fig_quot_lift()
fig_literal()
fig_nested()
fig_decl_table()
fig_loose()
fig_way1()
fig_way2()
fig_way1_fixed()
fig_infer_lambda()
fig_map()
fig_bad()
fig_families()
fig_params_check()
fig_params_examples()
fig_params_harder()
fig_params_heq()
fig_mutual_rec()

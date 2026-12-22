"""Optional camera-ready note. Use Python with ReportLab 4.4.10 installed."""

import json
import sys
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parents[1]
target = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "docs" / "graph-note.pdf"
c = Canvas(str(target), pagesize=(612, 792), invariant=1)
c.setTitle("The Price of Forgetting | When the graph changes")
c.setAuthor("Kamden Higgs | Higgs AI")
c.setSubject("Machine-checked research note on minimum edits in graph upgrades")
black = "#111B23"
muted = "#3D535F"
gold = "#00695E"
linecolor = "#B3CCCF"
cream = "#EFF6F5"
y = 0
page = 0
L = 50
W = 512


def text(x, top, s, font="Helvetica", size=10, ink=black, align="left"):
    c.setFillColor(HexColor(ink))
    c.setFont(font, size)
    width = c.stringWidth(s, font, size)
    if align == "right":
        x -= width
    if align == "center":
        x -= width / 2
    if x + width > 592 or x < 20:
        raise ValueError((s, x, width))
    c.drawString(x, 792 - top, s)


def line(x, a, x2, b, color=linecolor, w=0.65):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
    c.line(x, 792 - a, x2, 792 - b)


def area(x, a, w, h, color):
    c.setFillColor(HexColor(color))
    c.rect(x, 792 - a - h, w, h, stroke=0, fill=1)


def para(s, size=11.7, leading=14.5, gap=8, face="Times-Roman", color=black):
    global y
    p = Paragraph(
        s,
        ParagraphStyle(
            "text",
            fontName=face,
            fontSize=size,
            leading=leading,
            textColor=HexColor(color),
            splitLongWords=False,
        ),
    )
    _, h = p.wrap(W, 760)
    p.drawOn(c, L, 792 - y - h)
    y += h + gap


def start(label, title):
    global y, page
    page += 1
    text(L, 40, "HIGGS AI    /    RESEARCH", "Helvetica-Bold", 9, gold)
    text(562, 40, "COMBINATORICS     +     SOFTWARE SYSTEMS", "Helvetica", 8, muted, "right")
    line(L, 52, 562, 52)
    text(L, 80, label.upper(), "Helvetica-Bold", 9, gold)
    text(L, 114, title, "Times-Roman", 29)
    y = 131


def end():
    print("page", page, "content end", round(y))
    if y > 737:
        raise ValueError("page overflow")
    line(L, 742, 562, 742)
    text(
        L,
        760,
        "HIGGS AI     /     v0.2.0    /    REVIEW DRAFT     /     22 DEC 2026",
        "Helvetica",
        8,
        muted,
    )
    text(562, 760, f"{page:02}   /   03", "Courier-Bold", 9, gold, "right")
    c.showPage()


def head(s):
    global y
    text(L, y + 15, s, "Times-Bold", 15)
    y += 21


def panel(a, b):
    global y
    area(L, y, W, 61, cream)
    area(L, y, 3, 61, gold)
    text(L + 15, y + 24, a, "Times-Bold", 15)
    text(L + 15, y + 44, b, "Helvetica", 10, muted)
    y += 76


def trail(s):
    global y
    line(L, y + 3, 562, y + 3)
    text(L, y + 21, s, "Courier", 8.8, gold)
    y += 28


def table(headers, rows, offs):
    global y
    for n, row in enumerate([headers] + rows):
        area(L, y, W, 21, black if n == 0 else (cream if n % 2 == 1 else "#FFFFFF"))
        for x, s in zip(offs, row):
            text(
                L + x,
                y + 15,
                str(s),
                "Helvetica-Bold" if n == 0 else "Helvetica",
                9.6,
                "#FFF4D7" if n == 0 else black,
            )
        y += 21
    line(L, y, 562, y)
    y += 13


def diagram(twins):
    global y
    area(L, y, W, 179, black)
    for startx, name, tag in [(67, "left", "A"), (323, "right", "B")]:
        rec = twins[name]
        new = rec["wider"]["8"]
        count = new["changed_cells"]
        text(
            startx,
            y + 23,
            tag
            + "     /     "
            + str(count)
            + " changed "
            + ("readings" if count > 1 else "reading"),
            "Helvetica-Bold",
            12,
            "#FFF3D9",
        )
        for r, ids in enumerate(rec["clique_partition"]):
            base = y + 49 + 32 * r
            text(startx, base + 3, "K" + str(len(ids)), "Helvetica", 9, "#BFD2D8")
            for j, i in enumerate(ids):
                x = startx + 34 + 29 * j
                modified = rec["old_columns"][i] != new["new_columns"][i][:4]
                if modified:
                    area(x - 11, base - 11, 22, 22, "#FFCB73")
                else:
                    c.setFillColor(HexColor("#194645"))
                    c.setStrokeColor(HexColor("#84DFCE"))
                    c.circle(x, 792 - base, 11, fill=1, stroke=1)
                text(
                    x,
                    base + 3,
                    str(i),
                    "Helvetica-Bold",
                    9,
                    black if modified else "#FFFFFF",
                    "center",
                )
    y += 187


data = json.loads((root / "results" / "twins.json").read_text())
start(
    "The Price of Forgetting    /    Research note 02",
    "When a three-bit upgrade costs twice as much",
)
para(
    "Kamden Higgs   /   Higgs AI Research   /   Combinatorics and software systems",
    10,
    14,
    14,
    "Helvetica-Bold",
    gold,
)
para(
    "Two upgrades have the same number of jobs and required pairings, identical degrees and the same distribution of local triangle counts. Every feasible decoder for A must change at least two old readings. For B one suffices. Both bounds are sharp, and the gap scales to any positive number of copies."
)
head("What the receiver knows")
para(
    "A sender has two binary answers for a permitted pair of job IDs. One numeric code must let the receiver read either answer. Each pair must support all four outcomes. Initially there are four codes. Two central jobs, 0 and 1, can pair with each other and with every ordinary job. The upgrade keeps all old pairings, adds new ones among the ordinary jobs and uses all eight codes of a three-bit field. Job IDs stay fixed. There is no version tag."
)
diagram(data)
para(
    "Each row is a clique. Every pair in that row must work. Each vertical group may reuse one answer pattern. Squares show the changed jobs in an optimal upgrade. Other edges and both central jobs are omitted.",
    10,
    13,
    10,
    "Helvetica",
    muted,
)
head("Every ordinary job has 14 new neighbors")
para(
    "Each graph on the 20 ordinary jobs has 140 edges and 424 triangles. Each uses seven colors and has a clique of size seven. Six patterns can keep every old answer inside a clique. The two disjoint groups of seven in A therefore require at least two changes. B has a matching certificate with only one seven-job group."
)
panel(
    "The two minima are 2 of 88 readings and 1 of 88 readings.",
    "The counts concern changed meanings. Actual traffic and business costs require separate data.",
)
end()

start("Proof    /    Eight usable codes", "Six patterns fit without an edit")
para(
    "A decoder has one row per code and one column per job. Any two jobs required to pair must exhibit 00, 01, 10 and 11. With four rows each outcome occurs once. Sort by the central columns and complement individual columns in both tables as needed. Each ordinary job must then start with 0110 to pair with both 0011 and 0101. Undo these normalizations after the construction."
)
head("Lower bound")
para(
    "Two unchanged ordinary columns need both 01 and 10 in the four new bits. Their sets of 1 positions must therefore be incomparable by inclusion. The following six chains partition all 16 tails. Within each chain, bits only turn on. A clique can use at most one unchanged column per chain."
)
area(L, y, W, 69, cream)
for k, line_text in enumerate(
    [
        "0000  1000  1100  1110  1111       0100  0110  0111",
        "0010  1010  1011                   0001  1001  1101",
        "0101                               0011",
    ]
):
    text(69, y + 18 + k * 19, line_text, "Courier-Bold", 11, gold)
y += 82
head("A matching decoder")
para(
    "Give every job in a vertical group the same column. No required pair lies in one group. Each displayed column has four ones. Distinct balanced columns that are never complements must supply all four outcomes."
)
table(
    ["Job or group", "Old answers", "New column", "Edits per job"],
    [
        ("Central job 0", "0011", "00110011", "0"),
        ("Central job 1", "0101", "01010011", "0"),
    ]
    + [
        (f"Group {j + 1}", "0110", data["left"]["wider"]["8"]["new_columns"][i], str(int(j == 6)))
        for j, i in enumerate(data["left"]["clique_partition"][0])
    ],
    [12, 157, 279, 404],
)
para(
    "Only group 7 changes. Job 20 and job 21 change in A. Job 21 changes in B. Each changed ordinary cell damages two distinct old pair-code types, one per central neighbor. Moving the central answers cannot undo either change. The construction attains four affected types in A and two in B, out of 164."
)
trail("Check the edge lists and all columns in results/twins.json. Run python3 -B twins.py.")
end()

start("Scope    /    Evidence and limits", "Where the factor of two disappears")
table(
    ["Usable codes", "A  /  cells", "B  /  cells", "A  /  affected types", "B  /  affected types"],
    [("6", "14", "13", "28", "26"), ("8", "2", "1", "4", "2"), ("10", "0", "0", "0", "0")],
    [10, 113, 195, 276, 401],
)
para(
    "Replace each ordinary job by n independent copies, and every ordinary edge by all pairings between its two copy sets. Keep the two central jobs. Reusing the colors supplies an upper bound. Repeating the disjoint cliques supplies the matching lower bound. For every positive integer n the costs above multiply by n. At eight codes the extra n readings are a fraction n / (80n + 8) of the old readings."
)
head("The general principle")
para(
    "For 4 + 2m codes, m positive, let B = C(2m,m) and D = C(2m,m-1), with C denoting a binomial coefficient. Use q colors with q + 2 at most C(3+2m,m+1). The first B colors cost zero edits per job, the next 4D cost one, and the remaining colors cost two. This ordered palette supplies a feasible upper bound. A clique of size s forces at least the sum of the first s costs on its ordinary jobs alone."
)
para(
    "When the jobs partition into cliques and each clique uses an initial segment of the colors, the sums coincide. This includes complete multipartite graphs with groups ordered by size. The two examples keep their horizontal cliques after 28 cross-group edges are removed on each side. The five-cycle at six codes shows the limit. Every clique is free, yet one cell must change."
)
head("What can a reviewer verify?")
para(
    "Lean checks the graph masks, degrees and sorted local triangle counts for the base pair, and proves the optimum for every valid old table at the three budgets and all copy counts. The Python checks read the same masks and calculate prices from actual tables. The counting arguments for scaled graph statistics are by hand."
)
para(
    "The foundations include Meagher and Stevens on graph covering arrays (2005) and Wu and Hao on clique bounds for sum coloring (2013). The question here is the exact cost of preserving old numeric meanings. Priority remains open. This AI-assisted research draft has had no independent peer review."
)
head("Reproduce the result")
para(
    "Lean 4.24.0 and Python 3.9+. Run python3 -B verify.py from the repository root. Inspect the assumptions in docs/BLUEPRINT.md and the definitions and statements in docs/GRAPH_AUDIT.txt.",
    10.5,
    14,
    10,
    "Helvetica",
)
url = "https://github.com/KamHiggs/price-of-forgetting/tree/v0.2.0"
text(L, y + 11, url, "Helvetica-Bold", 10, gold)
c.linkURL(url, (L, 792 - y - 14, 450, 792 - y + 2), relative=0)
y += 18
end()
c.save()

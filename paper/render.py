"""Optional camera-ready note. Use Python with ReportLab 4.4.10 installed."""

import json
import sys
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parents[1]
target = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "docs" / "research-note.pdf"
c = Canvas(str(target), pagesize=(612, 792), invariant=1)
c.setTitle("The Price of Forgetting | Exact recall costs for binary covering arrays")
c.setAuthor("Kamden Higgs | Higgs AI")
c.setSubject("Machine-checked research note on upgrading a book graph to a complete graph")
black = "#191813"
muted = "#554D42"
gold = "#8B5312"
linecolor = "#D9C9B0"
cream = "#FCF5E9"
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


def para(s, size=11.7, leading=15.4, gap=10, face="Times-Roman", color=black):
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
    text(L, 760, "HIGGS AI     /     REVIEW DRAFT     /     22 DEC 2026", "Helvetica", 8, muted)
    text(562, 760, f"{page:02}   /   06", "Courier-Bold", 9, gold, "right")
    c.showPage()


def head(s):
    global y
    text(L, y + 15, s, "Times-Bold", 15)
    y += 23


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
        area(L, y, W, 23, black if n == 0 else (cream if n % 2 == 1 else "#FFFFFF"))
        for x, s in zip(offs, row):
            text(
                L + x,
                y + 15,
                str(s),
                "Helvetica-Bold" if n == 0 else "Helvetica",
                9.6,
                "#FFF4D7" if n == 0 else black,
            )
        y += 23
    line(L, y, 562, y)
    y += 13


start("01    /    Research question", "The Price of Forgetting")
para(
    "Exact recall costs for expanding a binary covering array from a book graph to a complete graph",
    15,
    18,
    12,
    "Times-Italic",
    gold,
)
para(
    "<b>Kamden Higgs</b> &nbsp; / &nbsp; Higgs AI &nbsp; &nbsp; &nbsp; Computational research with AI assistance",
    10,
    14,
    20,
    "Helvetica",
    muted,
)
para(
    "A release check passes. The primary report is withdrawn. A backup still supports the decision. Then the backup is withdrawn too. Only now does it matter whether the old receipt meant that a reserve check was on file.",
    13.1,
    17,
    12,
)
para(
    "Can the same jobs support more pairings? We count old pair reports that lose at least one correct reading. A second count tracks changed ID and code combinations. For this graph family both prices are exact."
)
panel(
    "At three bits, the price curve bends twice.",
    "With fixed IDs, nine jobs affect two types. At 25 jobs the marginal cost rises from two to four.",
)
data = json.loads((root / "results/curve.json").read_text())
series = next(q["items_and_recall"] for q in data["tests"] if q["rows"] == 8)
a = y
text(
    L,
    a + 8,
    "MINIMUM OLD TYPES TO REISSUE     /     8 AVAILABLE CODES",
    "Helvetica-Bold",
    8.7,
    gold,
)


def point(n, v):
    return 84 + (n - 3) * 14.1, a + 165 - v * 1.8


for tick in (0, 32, 76):
    x, z = point(3, tick)
    line(x, z, 536, z)
    text(x - 9, z + 3, str(tick), "Helvetica", 9, muted, "right")
px, pz = point(*series[0])
for n, v in series:
    x, z = point(n, v)
    if n in (3, 8, 24, 35):
        line(x, z, x, a + 165, linecolor, 0.5)
        text(x, a + 180, str(n), "Helvetica", 9, muted, "center")
    if n > 3:
        line(px, pz, x, z, gold, 2.2)
    c.setFillColor(HexColor(gold))
    c.circle(x, 792 - z, 2.3, fill=1, stroke=0)
    px, pz = x, z
text(115, a + 53, "No recall", "Times-Italic", 12, muted)
text(260, a + 70, "+2 per job", "Times-Italic", 12, muted)
text(439, a + 131, "+4 per job", "Times-Italic", 12, gold)
text(311, a + 198, "NUMBER OF JOBS INCLUDING BOTH ANCHORS", "Helvetica", 8.1, muted, "center")
y += 214
para(
    "<b>How to read the plot.</b> Each point is a separate upgrade with that many original jobs. A type is one pair and its two status bits. One type can correspond to many outstanding copies. At 36 jobs eight codes are insufficient even from scratch.",
    10.4,
    14,
    9,
    "Helvetica",
    muted,
)
para(
    "<b>Scope.</b> Synthetic handoffs with no version tag. Page 5 allows extra IDs. The Lean proof concerns the mathematics. The planner and interface have separate software tests. Priority and field performance remain open.",
    10.4,
    14,
    0,
    "Helvetica",
    muted,
)
end()

start("02    /    Definitions and result", "What an old receipt promises")
para(
    "There are <i>k</i> ordinary jobs, called leaves, and two central jobs, called anchors. The old graph has the anchor pair and both anchor-to-leaf pairs for every leaf. The new graph permits all pairs on the same <i>k</i> + 2 jobs. Every pair can carry any of four ordered yes/no status assignments."
)
para(
    "One desk knows the pair and its two reserve bits, but cannot see the selected endpoint. The receiver gets the stable ID of one endpoint from a second desk, plus a single code from the first. Both endpoint selections must work. The receiver gets no pair, generation, length or timing hint. A deterministic table has codes as rows and jobs as columns."
)
head("From a workflow to a covering array")
para(
    "For each allowed pair the corresponding columns must display 00, 01, 10 and 11. This is the binary strength-two covering condition on a graph [1]. It is necessary because withdrawing both public reports reveals the reserve status. It is sufficient because a matching row supplies the right reserve for either selection, at every prefix."
)
para(
    "The old table <i>T</i> has four rows. Each old pair therefore uses every row exactly once. Given a new table <i>U</i>, charge one unit for each old pair and old row on which either endpoint changes. Count a pair once if both change. This counts exactly the old types with a possible future disagreement. Rows keep their numeric identities."
)
para(
    "<b>Example.</b> Job 6, code 2 originally means a reserve check exists. Reinterpreting that code under the cheapest eight-row decoder in our sample loses that fact. Reissuing both affected types at code 4 restores it.",
    10.4,
    13.5,
    12,
    "Helvetica",
    muted,
)
head("Theorem 1   /   Uniform reissue price")
para(
    "Take any valid <i>T</i> and any even final row count <i>N</i> = 4 + 2<i>m</i>, with <i>m</i> at least one. Write <i>B</i> = C(2<i>m</i>, <i>m</i>) and <i>D</i> = C(2<i>m</i>, <i>m</i> - 1), where C is a binomial coefficient. A complete table exists exactly when <i>k</i> + 2 is at most C(<i>N</i> - 1, <i>N</i>/2 - 1). Within that range the smallest possible charge is"
)
panel(
    "P(k, m) = max { 0,   2(k - B),   4(k - B - 2D) }.",
    "For N = 8, B = 6 and D = 4. The two bends are at 6 and 22 leaves, plus the two anchors.",
)
para(
    "The receiver can allocate all 2<super>b</super> code values of a fixed <i>b</i>-bit field, leaving unused rows arbitrary. Thus the even-row result covers every <i>b</i> of three or more. Two bits suffice only for one leaf. Fewer bits cannot cover the anchor pair. A prescribed odd number of codes is a different optimization problem."
)
trail("Lean    Upgrade.attainable    Upgrade.fixed_width    Meaning.affected_iff")
end()

start("03    /    Proof", "Two independent lower bounds")
para(
    "<b>Normalize.</b> Complement each column of both tables if its original first bit is one. This preserves coverage and the price. In the old table the anchors realize all four patterns. A leaf must meet each anchor in all four patterns as well, so its four bits are the parity of the two anchor columns, up to a complement fixed by normalization. All old leaves therefore share a prefix <i>p</i> with two ones.",
    11.6,
    15,
)
head("1    Count the leaves that can stay unchanged")
para(
    "For any two unchanged leaves, the original four rows give neither 01 nor 10. Their sets of new one-positions must be incomparable by inclusion. Such a family is called an antichain. Its size is at most <i>B</i>, by the middle-layer bound [2, 3]. Every changed leaf cell damages two different old pair-row types, one for each anchor, even if those anchors also change. The charge is at least 2(<i>k</i> - <i>B</i>)."
)
head("2    Count the leaves that can change just once")
para(
    "Group the four old positions into two pairs by the old value of anchor zero. Each pair contains one zero and one one of <i>p</i>. For each pair separately, count leaves whose prefix stays fixed or changes in just one position of that pair. The allowed prefixes form a chain, with the original prefix between a downward and an upward edit."
)
panel(
    "Example     0010   <   0110   <   1110",
    "Within one pair of positions, the three prefixes are ordered by inclusion of their ones.",
)
para(
    "Together with the 2<i>m</i> suffix bits these leaves form an antichain in a three-element chain times a Boolean cube. Its width is at most <i>B</i> + 2<i>D</i>. To see it, partition the cube into symmetric chains [3]. There are <i>B</i> chains, of which <i>D</i> contain more than one element because those visit rank <i>m</i> - 1. A singleton contributes at most one point to the product antichain. Any other chain contributes at most three, one per prefix."
)
para(
    "An unchanged leaf gets two counts across the two groups. A leaf with one edit gets one, and a leaf with two or more gets zero. Hence the number of changed leaf cells is at least 2<i>k</i> - 2(<i>B</i> + 2<i>D</i>). Doubling gives the last term of Theorem 1. This argument allows arbitrary old edits and arbitrary suffixes."
)
head("Why no larger instance fits")
para(
    "Normalize the final table alone at its first row. The remaining <i>N</i> - 1 bits of all columns must form an antichain. Its middle layer has size C(<i>N</i> - 1, <i>N</i>/2 - 1), the classical even-row capacity [2]."
)
trail("Lean    Family.min_touched    Prism.fits    Prism.price_bound    Upgrade.necessary")
end()

start("04    /    Proof and construction", "How to attain the bound")
para(
    "Use balanced columns, each with exactly <i>N</i>/2 ones. Two such columns cover all four assignments whenever they are different and are not complements. Equal weight gives both mixed patterns. Intersecting ones give 11 and the same number of shared zeros gives 00."
)
head("Fill the middle layer")
para(
    "Give the anchors balanced suffixes and keep up to <i>B</i> leaves unchanged, with distinct weight-<i>m</i> suffixes. To add the next 4<i>D</i> leaves, flip one old cell in each. For a 0-to-1 change use a suffix of weight <i>m</i> - 1. For a 1-to-0 change use the complement of such a suffix. Within each edited position use distinct tags. Across different positions the same tags may be reused."
)
para(
    "The resulting columns all have half weight. Two leaves agree somewhere in their four old positions, and are distinct by position or tag. A leaf and an anchor used to agree twice and disagree twice, so one flip leaves both kinds of positions. The anchor pair is unchanged. This attains the first two segments of the curve."
)
head("Fill the remaining complement classes")
para(
    "A balanced column and its complement are a single class. Orienting its last bit to one shows there are C(<i>N</i> - 1, <i>N</i>/2 - 1) classes. Pick an unused class per remaining leaf. One of its two orientations differs from that leaf's old four bits at most twice. Each such addition costs at most four types, matching the second lower bound. Undo normalization. This completes the proof."
)
panel(
    "Eight codes     /     B = 6, D = 4",
    "6 untouched leaves + 16 single edits + up to 11 double edits + 2 anchors = 35 jobs.",
)
head("When some records matter more")
para(
    "Let <i>d</i> = <i>k</i> - <i>B</i>. For 0 through <i>D</i>, every choice of <i>d</i> leaves and one position per chosen leaf works. Any successful repair must touch at least <i>d</i> leaves. Taking one edit on each of any <i>d</i> of those leaves gives a feasible repair that damages a subset of the same receipt types. For nonnegative prices we can therefore pick each leaf's cheapest permitted position and take the <i>d</i> cheapest leaves."
)
para(
    "For <i>d</i> between zero and 4<i>D</i>, attaining price 2<i>d</i> forces exactly <i>d</i> leaves with a single edit and no anchor changes. Each such assignment has capacity <i>D</i> per old position. The unchanged leaves together with those changed only at one position project to an antichain in 2<i>m</i> + 1 bits, of size at most <i>B</i> + <i>D</i>. The construction attains these limits. A capacitated matching solves this narrower pricing question."
)
trail("Lean    Upgrade.minimum_recall    Family.domination    Family.exact_slots")
end()

start("05    /    Addresses and identity", "Two prices, one repair")
para(
    "The nine-job example breaks two old report types. One pairs job 6 with job 0, the other with job 1. Both used code 2. For jobs 0 and 1 the readings at code 2 stay correct. If the receiver already chose a job, only the key (6, 2) changes. A key can have any number of copies."
)
head("Theorem 2   /   Allowing extra addresses")
para(
    "Keep the graph, capacity condition and even row count of Theorem 1. Allow <i>p</i> spare addresses, from zero through <i>k</i> - 1. The address desk can distinguish new issues and must assign each job one address for all its new reports, independent of its partner, status and code. Old issues still use their original IDs. The receiver gets no separate version tag."
)
panel(
    "Affected types = P(k - p, m). Minimum changed keys = P(k - p, m) / 2.",
    "One plan attains both minima. A shared directory identifies the job for either generation.",
)
head("Why changing every address cannot do better")
para(
    "Two different jobs must receive distinct new addresses to represent unequal statuses. Thus at most <i>p</i> old leaf addresses can fall out of use. Every active pair still needs coverage. In each counting argument on page 3, allow up to <i>p</i> inactive leaves in addition to the capacity bound. This gives the lower bound with <i>k</i> replaced by <i>k</i> - <i>p</i>."
)
para(
    "For the key bound, restore the old anchor bits only for counting. The active leaf pairs still have coverage. The same bounds apply, and now each changed leaf key affects exactly two types, one per anchor. Restoring anchors cannot increase the count of changed keys. This argument permits arbitrary job-only address maps."
)
para(
    "For attainment, repair the retained leaves as on page 4. Extend the family of columns to all jobs, placing the extra columns at spare addresses. Preserve the old readings of the moved leaves and both anchors. Map each alias back to its job. The two-per-key count now holds in the actual plan."
)
head("A 25-job decision")
para(
    "With eight codes, fixed addresses cost 36 of 188 types and 18 of 100 keys. Using the seven spare addresses in the same five-bit field lowers those numbers to 20 and 10. Sending a new report to an old address by mistake can silently change the answer. When a reliable version tag is available, keeping both decoders can avoid all changed readings."
)
trail("Lean    Readings.unrestricted    Readings.joint    Readings.old_failure    Review.worked")
end()

start("06    /    Checks, limits and references", "What would change the decision?")
para(
    "For nine total jobs, the original four codes support 15 pairs and 60 receipt types. A complete replacement must support 36 pairs. A separate proof covers seven codes, which falls outside the even-row theorem."
)
table(
    ["New codes", "Field bits", "Replace", "Keep", "Interpretation"],
    [
        [9, 4, 0, 60, "Keep all old meanings"],
        [8, 3, 2, 58, "Smallest recall at three bits"],
        [7, 3, 8, 52, "Save a row, keep the same field width"],
        [6, 3, 12, 48, "Smallest possible codebook"],
    ],
    [11, 94, 166, 233, 287],
)
para(
    "<b>A spare address can change the answer.</b> Four address bits already accommodate 16 IDs. If the address desk knows the issue generation, it can give job 8 a spare address, 9, on new issues. We checked that all 60 old types then survive with eight codes and no wider field. This relaxes the stable-ID assumption. Use versioning when available."
)
para(
    "<b>A pricing trap.</b> With seven jobs and six codes, a constructed price list makes the cheapest six-type repair cost 204 units. An eight-type repair costs just 8. A minimum-type objective can be a poor proxy for total cost. All prices are illustrative."
)
para(
    "<b>Verification.</b> Lean 4.24.0 checks the model and theorems. A separate Python oracle permitted every valid ordered anchor choice at six rows and matched the formula for all feasible sizes. The offline interface, software and test inputs were checked separately. No real receipts, deployment, language-model benchmark or field savings are measured."
)
head("Research context")
para(
    "Covering arrays, symmetric chains, functional compression and reuse of seed tests are established tools. The candidate contribution is the exact charge for changing old pair-row readings in this specific graph expansion. We found no identical theorem in a targeted search. Priority remains unverified.",
    10.5,
    13.5,
    9,
    "Helvetica",
    muted,
)
refs = [
    (
        "[1] Meagher and Stevens. Covering arrays on graphs. JCT B, 2005.",
        "https://doi.org/10.1016/j.jctb.2005.03.005",
    ),
    (
        "[2] Lawrence et al. A Survey of Binary Covering Arrays. NIST.",
        "https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=51256",
    ),
    (
        "[3] Srinivasan. Symmetric chains and the binary Hamming scheme. arXiv:1001.0280.",
        "https://arxiv.org/abs/1001.0280",
    ),
    (
        "[4] Bombarda and Gargantini. On the Completion of Partial Combinatorial Test Suites. 2025.",
        "https://link.springer.com/article/10.1007/s42979-025-03937-y",
    ),
    (
        "[5] Feizi and Medard. On Network Functional Compression. arXiv:1011.5496.",
        "https://arxiv.org/abs/1011.5496",
    ),
]
for label, url in refs:
    text(L, y + 10, label, "Helvetica", 9, gold)
    c.linkURL(url, (L, 792 - y - 13, L + W, 792 - y + 1), relative=0)
    y += 14
y += 8
para(
    "Research direction by Kamden Higgs. Codex developed the formalization, code and draft with AI design critiques from Claude Code, Gemini and Solara (ChatGPT). This draft has no independent peer review.",
    9,
    11,
    0,
    "Helvetica",
    muted,
)
end()
c.save()

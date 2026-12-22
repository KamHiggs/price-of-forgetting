"""Weighted migrations for complete upgrades of a book graph.

The old graph has anchors 0 and 1, plus k leaves. The final graph is complete.
Use r=2m extra rows, B=choose(r,m), D=choose(r,m-1), d=k-B.
construct: 0<=d<=4D with up to D edits per row. best: 0<=d<=D.
For the outer band see matching.py and docs/THEORY.md.
Rows contain numeric bits. Costs are per old (pair,word) type. No live actions.
"""

from itertools import combinations
from math import comb


def validate(old, r):
    if (
        not isinstance(old, (list, tuple))
        or len(old) != 4
        or any(not isinstance(row, (tuple, list)) for row in old)
    ):
        raise ValueError("need four old rows")
    n = len(old[0])
    if type(r) is not int or r < 2 or r % 2 or r > 24:
        raise ValueError("implementation requires an even suffix of 2..24")
    m = r // 2
    d = n - 2 - comb(r, m)
    if not 0 <= d <= 4 * comb(r, m - 1):
        raise ValueError("outside the proved band")
    if any(len(row) != n or any(type(v) is not int or v not in (0, 1) for v in row) for row in old):
        raise ValueError("malformed row")
    for i in (0, 1):
        for j in range(i + 1, n):
            if len({(row[i], row[j]) for row in old}) != 4:
                raise ValueError("uncovered old edge")
    return d


def construct(old, r, pivots):
    """pivots maps chosen leaf ID to the old cell's row number."""
    d = validate(old, r)
    n = len(old[0])
    if (
        not isinstance(pivots, dict)
        or len(pivots) != d
        or any(
            type(i) is not int or not 2 <= i < n or type(s) is not int or not 0 <= s < 4
            for i, s in pivots.items()
        )
    ):
        raise ValueError("need one old row per chosen leaf")
    start = [list(row) for row in old]
    for i, s in pivots.items():
        start[s][i] ^= 1
    # A complement on each leaf makes its four old bits match every other
    # normalized leaf. Apply the inverse flip only when writing the suffix.
    m = r // 2
    mid = iter(combinations(range(r), m))
    if any(list(pivots.values()).count(j) > comb(r, m - 1) for j in range(4)):
        raise ValueError("infeasible edit locations: too many in one row")
    low = [iter(combinations(range(r), m - 1)) for _ in range(4)]
    suffix = [[int(j < m), int(j < m)] for j in range(r)]
    for i in range(2, n):
        if i in pivots:
            support = set(next(low[pivots[i]]))
            invert = old[pivots[i]][i]  # undoes both orientation choices
        else:
            support = set(next(mid))
            invert = old[0][i]
        for j, row in enumerate(suffix):
            row.append(int(j in support) ^ invert)
    return start + suffix


def priced_options(old, r, counts):
    """counts[anchor][leaf-2][old word] is a cost or None if protected.
    The anchor-anchor pair is never touched. Ties prefer smaller identifiers.
    """
    d = validate(old, r)
    k = len(old[0]) - 2
    seq = (list, tuple)
    if (
        not isinstance(counts, seq)
        or len(counts) != 2
        or any(
            not isinstance(row, seq)
            or len(row) != k
            or any(
                not isinstance(c, seq)
                or len(c) != 4
                or any(v is not None and (type(v) is not int or v < 0) for v in c)
                for c in row
            )
            for row in counts
        )
    ):
        raise ValueError("supply nonnegative costs or null, 2 by k by 4")
    choices = []
    for i in range(k):
        options = []
        for s in range(4):
            a, b = counts[0][i][s], counts[1][i][s]
            if a is not None and b is not None:
                options.append((a + b, i + 2, s))
        choices.append(options)
    return d, choices


def best(old, r, counts):
    """Minimum price over arbitrary repairs. Restricted to the inner band."""
    d, groups = priced_options(old, r, counts)
    if d > comb(r, r // 2 - 1):
        raise ValueError("use matching.best_minimum_types for the wider band")
    choices = [min(g) for g in groups if g]
    if len(choices) < d:
        return None
    selected = sorted(choices)[:d]
    pivots = {i: s for cost, i, s in selected}
    return dict(
        cost=sum(cost for cost, i, s in selected), pivots=pivots, rows=construct(old, r, pivots)
    )

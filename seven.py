"""All 2^21 labeled graphs on seven ordinary jobs. Standard library only."""

import json
from collections import Counter
from itertools import combinations, product

from graph_checks import book, covers, fits, prices
from twins import ANCHORS, ORDINARY, relaxed

N = 7
PAIRS = list(combinations(range(N), 2))
SIZE = 1 << len(PAIRS)
if not __debug__:
    raise SystemExit("Use normal Python so checks are enabled.")


def partitions(prefix=(0,)):
    # Restricted growth strings visit each set partition exactly once.
    if len(prefix) == N:
        yield prefix
        return
    for label in range(max(prefix) + 2):
        yield from partitions(prefix + (label,))


def close_down(values):
    # Every subgraph can reuse its supergraph's plan or relaxed assignment.
    for bit in range(len(PAIRS)):
        step = 1 << bit
        for start in range(0, SIZE, 2 * step):
            for i in range(start, start + step):
                if values[i] > values[i + step]:
                    values[i] = values[i + step]


def run():
    lo, hi = (bytearray([255]) * SIZE for _ in range(2))
    # Any untouched vertex has one of four raw suffixes. Ignore the central
    # jobs. Even a single old change buys *every* edge incident to that job
    # in the relaxation. This can only underestimate the cost.
    for xs in product(["011000", "011001", "011010", "011011", None], repeat=N):
        mask = sum(
            1 << t
            for t, (i, j) in enumerate(PAIRS)
            if xs[i] is None or xs[j] is None or covers(xs[i], xs[j])
        )
        lo[mask] = min(lo[mask], xs.count(None))
    legacy = book(N + 2)
    old = ["0011", "0101"] + ["0110"] * N
    assert fits(old, legacy)
    for labels in partitions():
        order = sorted(set(labels), key=lambda k: (-labels.count(k), k))
        cols = [ORDINARY[order.index(k)] for k in labels]
        full = list(ANCHORS) + cols
        assert fits(full, legacy)
        reports, edits = prices(old, full, legacy)
        assert reports == 2 * edits
        mask = sum(1 << t for t, (i, j) in enumerate(PAIRS) if covers(cols[i], cols[j]))
        hi[mask] = min(hi[mask], edits)
    close_down(lo)
    close_down(hi)
    # Inspect the whole discrepancy set before strengthening any bound.
    gaps = [i for i in range(SIZE) if lo[i] != hi[i]]
    assert gaps == [SIZE - 1] and (lo[-1], hi[-1]) == (5, 6)
    lo[-1] = max(lo[-1], relaxed()[0][N])
    assert lo == hi and max(hi) == 6
    return {
        "jobs_beside_two_anchors": N,
        "upgraded_codes": 6,
        "labeled_graphs": SIZE,
        "column_layout": "four fixed old rows, two free suffix bits",
        "relaxation_gaps_before_clique_check": len(gaps),
        "sole_gap": "K7, relaxed 5 versus attainable 6 cells",
        "remaining_gaps_after_clique_check": 0,
        "minimum_cells_histogram": {str(i): n for i, n in sorted(Counter(hi).items())},
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

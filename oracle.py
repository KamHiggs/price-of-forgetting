"""Independent small-instance controls, with no imports from the compiler."""

import json
from itertools import combinations, product
from math import ceil, log2


def frontier(data):
    """Try all bit maps, including redundant encodings. No partition pruning."""
    worlds = data["worlds"]
    names = [sorted({w[s] for w in worlds}) for s in ("left", "right")]
    # It suffices to separate exactly the pairs requiring different answers.
    must = {
        (
            names[0].index(w["left"]),
            names[0].index(v["left"]),
            names[1].index(w["right"]),
            names[1].index(v["right"]),
        )
        for w, v in combinations(worlds, 2)
        if json.dumps(w["outputs"], sort_keys=True) != json.dumps(v["outputs"], sort_keys=True)
    }

    def exists(a, b):
        for x in product(range(2**a), repeat=len(names[0])):
            need = {(j, k) for u, v, j, k in must if x[u] == x[v]}
            if any(j == k for j, k in need):
                continue
            for y in product(range(2**b), repeat=len(names[1])):
                if all(y[j] != y[k] for j, k in need):
                    return True
        return False

    feasible = []
    for p in product(*(range(ceil(log2(len(s))) + 1) for s in names)):
        if not any(a <= p[0] and b <= p[1] for a, b in feasible) and exists(*p):
            feasible.append(p)
    return feasible


def clique_size(vertices, edge):
    """Branch and bound on the graph of compatible free column choices."""
    v = list(vertices)
    neighbors = [{j for j, y in enumerate(v) if j != i and edge(x, y)} for i, x in enumerate(v)]
    best = 0

    def visit(open_set, size):
        nonlocal best
        best = max(size, best)
        while open_set and size + len(open_set) > best:
            i = open_set.pop()
            visit(open_set & neighbors[i], size + 1)

    visit(set(range(len(v))), 0)
    return best


def capacity(rows):
    # Fix a zero first row by individually complementing columns.
    # Each pair must have all four possible values.
    def valid(x, y):
        return len(set(zip(x, y))) == 4

    return clique_size([(0,) + x for x in product(range(2), repeat=rows - 1)], valid)


def five_anchors(extra):
    # Independently check the five-row case for *all* possible normalized
    # anchors and appended patterns, ignoring suffix values on the anchors.
    # The old prefix must already cover all anchor edges.
    def ok(x, y):
        return len(set(zip(x, y))) == 4

    cols = [(0,) + v for v in product(range(2), repeat=4)]
    best = 0
    for x, y in combinations(cols, 2):
        if ok(x, y):
            leaves = [
                c + s
                for c in cols
                if ok(c, x) and ok(c, y)
                for s in product(range(2), repeat=extra)
            ]
            best = max(best, clique_size(leaves, ok))
    return best


def locked_capacity(extra):
    # After column flips and row permutations the two anchors are 0011,0101.
    # Enumerate *every* compatible four-bit prefix before adding suffixes.
    def ok(x, y):
        return len(set(zip(x, y))) == 4

    return clique_size(
        [
            v + s
            for v in product(range(2), repeat=4)
            if v[0] == 0 and ok(v, (0, 0, 1, 1)) and ok(v, (0, 1, 0, 1))
            for s in product(range(2), repeat=extra)
        ],
        ok,
    )


def six_row_prices():
    """Exhaustive uniform-cost control. No structural theorem or restriction
    on anchor edits, column weights or positions. Standard old 0011,0101,0110.
    Enumerate all 64 six-bit columns for each anchor. Leaves are interchangeable.
    """
    columns = range(64)

    def adjacent(a, b):
        return len({((a >> j) & 1, (b >> j) & 1) for j in range(6)}) == 4

    # For a leaf, either orientation covers exactly the same pairs.
    # A collection cannot use a column and its complement together.
    neighbors = [sum(1 << j for j in range(32) if adjacent(i, j)) for i in columns]
    inf = 10000
    lowest = [inf] * 33
    visited = 0
    count = 0
    for a, b in product(columns, repeat=2):
        if not adjacent(a, b):
            continue
        count += 1
        x = (a ^ 12) & 15
        y = (b ^ 10) & 15
        anchor_cost = bin(x | y).count("1")

        def price(c):
            z = (c ^ 6) & 15
            return bin(x | z).count("1") + bin(y | z).count("1")

        cost = [min(price(c), price(63 - c)) for c in range(32)]

        def visit(candidates, taken, fee):
            nonlocal visited
            visited += 1
            lowest[taken] = min(lowest[taken], fee)
            while candidates:
                low = candidates & -candidates
                candidates ^= low
                v = low.bit_length() - 1
                visit(candidates & neighbors[v], taken + 1, fee + cost[v])

        visit(neighbors[a] & neighbors[b], 0, anchor_cost)
    return dict(
        ordered_anchors=count,
        cliques_including_empty=visited,
        cheapest_by_leaf_count=[x for x in lowest[1:] if x < inf],
    )

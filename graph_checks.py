"""Direct finite checks of the graph boundary. Python 3.9+, standard library only."""

from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Use normal Python so checks are enabled.")


def covers(x, y):
    return len(set(zip(x, y))) == 4


def fits(cols, pairs):
    return all(covers(cols[i], cols[j]) for i, j in pairs)


def prices(old, new, legacy):
    changed = [sum(a != b for a, b in zip(x, y)) for x, y in zip(old, new)]
    reports = sum(
        (old[i][r], old[j][r]) != (new[i][r], new[j][r]) for i, j in legacy for r in range(4)
    )
    return reports, sum(changed)


def book(n):
    return [(i, j) for i in range(2) for j in range(i + 1, n)]


def old_graph_changes():
    # One fixed original table. Only the set of chargeable old pairs changes.
    old = ["0011", "0101", "0110", "0110", "0110"]
    # First leaf is edited at row zero, with a matching tail to keep it balanced.
    new = ["001101", "010101", "111000", "011001", "011010"]
    target = list(combinations(range(5), 2))
    assert fits(old, book(5)) and fits(new, target)
    assert prices(old, new, book(5)) == (2, 1)
    missing = [e for e in book(5) if e != (1, 2)]
    assert prices(old, new, missing) == (1, 1)
    # No possible 2-row extension without a change, even ignoring both anchors.
    assert not any(
        fits(["0110" + x for x in tails], combinations(range(3), 2))
        for tails in product(["00", "01", "10", "11"], repeat=3)
    )
    print("Same old table, one fewer spoke. Optimal affected types 2 -> 1.")
    # Without the old anchor edge, the *same graph* has two different prices.
    a = [e for e in book(5) if e != (0, 1)]
    split = ["001101", "001110", "010101", "010110", "011001"]
    original = [x[:4] for x in split]
    assert fits(original, a) and fits(split, target)
    assert prices(original, split, a) == (0, 0)
    assert fits(old, a) and prices(old, new, a) == (2, 1)
    print("Old K2,3, same target K5. Two different starting tables cost 2 and 0.")


def one_missing_pair():
    # At eight codes the six weight-two tails are all the available colors.
    tails = [f"{i:04b}" for i in range(16) if bin(i).count("1") == 2]
    new = ["00110011", "01010011"] + ["0110" + s for s in tails + tails[:1]]
    old = [col[:4] for col in new]
    missing = [e for e in combinations(range(9), 2) if not covers(new[e[0]], new[e[1]])]
    assert missing == [(2, 8)] and fits(old, book(9))
    assert prices(old, new, book(9)) == (0, 0)
    print("Nine jobs. Only pair (2,8) fails. All old readings preserved.")
    print("Columns:", " ".join(new))


def triangle_costs():
    # Encode each of the 2^15 target graphs on six ordinary jobs as an edge mask.
    pairs = list(combinations(range(6), 2))
    size = 1 << len(pairs)
    lower, upper, predicted = ([1000] * size for _ in range(3))
    prefix = "0110"
    tails = ["00", "01", "10", "11"]
    old = ["0011", "0101"] + [prefix] * 6
    legacy = book(8)
    assert fits(old, legacy)
    # Relax the actual table. Untouched leaves have one of the four possible
    # tails. A changed leaf is charged only one edit and can satisfy ANY edge.
    # Ignoring all constraints on anchors can only reduce cost. Different touched
    # leaves still damage disjoint old edge-row types, two per edited leaf.
    for assignment in product([prefix + tail for tail in tails] + [None], repeat=6):
        mask = sum(
            1 << t
            for t, (i, j) in enumerate(pairs)
            if assignment[i] is None
            or assignment[j] is None
            or covers(assignment[i], assignment[j])
        )
        lower[mask] = min(lower[mask], assignment.count(None))

    def edited(s):
        x = prefix[s]
        return prefix[:s] + str(1 - int(x)) + prefix[s + 1 :] + x * 2

    # Explicit feasible replacements. Validate the full columns, all old pairs,
    # and both cost functions from raw bits, without the project library.
    for labels in product([0, 1, 2], repeat=6):
        mask = sum(
            1 << t
            for t, (i, j) in enumerate(pairs)
            if 2 in (labels[i], labels[j]) or labels[i] != labels[j]
        )
        predicted[mask] = min(predicted[mask], labels.count(2))
        if labels.count(2) > 4:
            continue
        tags = iter(edited(s) for s in range(4))
        leaves = [next(tags) if c == 2 else prefix + ("01", "10")[c] for c in labels]
        table = ["001101", "010101"] + leaves
        assert fits(table, legacy)
        fee, count = prices(old, table, legacy)
        assert fee == 2 * count
        actual = sum(1 << t for t, (i, j) in enumerate(pairs) if covers(leaves[i], leaves[j]))
        upper[actual] = min(upper[actual], count)

    # Any layout that works on G works on every subgraph of G.
    for data in [lower, upper, predicted]:
        for i in range(len(pairs)):
            bit = 1 << i
            for x in range(size):
                if x & bit:
                    data[x ^ bit] = min(data[x ^ bit], data[x])
    assert lower == predicted == upper and max(upper) <= 4
    print("All 32,768 labeled six-leaf target graphs passed. N=6, fixed book input.")
    print(
        "Affected types -> number of target graphs:",
        sorted(Counter(2 * x for x in upper).items()),
    )

    def example(first, second):
        edges = set(combinations(first, 2)) | set(combinations(second, 2))
        assert len(edges) == 6
        return 2 * upper[sum(1 << pairs.index(e) for e in edges)]

    assert example([0, 1, 2], [0, 3, 4]) == 2
    assert example([0, 1, 2], [3, 4, 5]) == 4
    print("Two triangles sharing a vertex plus an isolate cost 2. Disjoint triangles cost 4.")


if __name__ == "__main__":
    one_missing_pair()
    old_graph_changes()
    triangle_costs()

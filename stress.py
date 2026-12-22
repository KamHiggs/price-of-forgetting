"""Exhaust all choices in the small bands and test larger constructions."""

import json
import random
from itertools import combinations, product
from math import comb

import book
import receipts


def check(old, new, pivots):
    # Independently compare all old cells then project all rows to each pair.
    actual = {(i, s) for s, row in enumerate(old) for i, x in enumerate(row) if new[s][i] != x}
    if actual != set(pivots.items()):
        raise AssertionError(("unexpected edits", actual, pivots))
    cols = list(zip(*new))
    full = (1 << len(new)) - 1
    masks = [sum(z << i for i, z in enumerate(c)) for c in cols]
    for x, y in combinations(masks, 2):
        if not (x & y and x & ~y and y & ~x and (x | y) != full):
            raise AssertionError(("uncovered", x, y, pivots))


def varied(n, rng):
    rows = receipts.greedy(n, 1)
    signs = [rng.randrange(2) for _ in range(n)]
    rng.shuffle(rows)
    return [[x ^ s for x, s in zip(row, signs)] for row in rows]


def run():
    rng = random.Random(20917)
    tally = []
    for r in (2, 4):
        m = r // 2
        for d in range(1, comb(r, m - 1) + 1):
            k = comb(r, m) + d
            cnt = 0
            # Enumerate every location choice. Vary row permutation and sign
            # between subsets. This is not a cross product over all old tables.
            for touched in combinations(range(2, k + 2), d):
                old = varied(k + 2, rng)
                for positions in product(range(4), repeat=d):
                    pivots = dict(zip(touched, positions))
                    check(old, book.construct(old, r, pivots), pivots)
                    cnt += 1
            if cnt != comb(k, d) * 4**d:
                raise AssertionError("count")
            tally.append(dict(extra=r, leaves=k, changed=d, choices=cnt))
    large = []
    for r in (6, 8, 10, 12):
        m = r // 2
        for d in (1, comb(r, m - 1) // 2, comb(r, m - 1)):
            k = comb(r, m) + d
            old = varied(k + 2, rng)
            prices = [
                [[rng.randrange(1, 1000) for _ in range(4)] for _ in range(k)] for _ in range(2)
            ]
            plan = book.best(old, r, prices)
            check(old, plan["rows"], plan["pivots"])
            large.append(
                dict(extra=r, leaves=k, changed=d, price=plan["cost"], pairs_checked=comb(k + 2, 2))
            )
    return dict(all_choices=tally, seeded_examples=large)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

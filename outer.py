"""Checks spanning the four independent row capacities."""

import json
import random
from itertools import combinations, product
from math import comb

import book
import matching
import receipts as R
import stress


def boundary_case():
    # Two inexpensive old rows. Edits on the other two cost 100 per type.
    old = R.greedy(7, 1)
    prices = [[[1, 1, 100, 100] for _ in range(5)] for _ in range(2)]
    plan = matching.best_minimum_types(old, 2, prices)
    cols = ["001101", "010101", "011001", "011010", "111000", "001011", "101001"]
    other = list(zip(*(map(int, c) for c in cols)))
    lost = R.recalls(old, other, R.edges(7, 2))
    cost = sum(prices[x["receipt"][0]][x["receipt"][1] - 2][x["old"]] for x in lost)
    if plan["cost"] != 204 or cost != 8 or len(lost) != 8 or R.missing(other, R.edges(7, 7)):
        raise AssertionError("weighted counterexample")
    return dict(
        items=7,
        extra=2,
        minimum_types=6,
        minimum_price_at_six_types=plan["cost"],
        more_changes=dict(types=len(lost), price=cost, columns=cols),
        warning="Minimizing the number of types can sacrifice total price.",
    )


def run():
    rng = random.Random(184)
    small = []
    for d in range(5):
        k = 2 + d
        old = stress.varied(k + 2, rng)
        yes = no = 0
        for items in combinations(range(2, k + 2), d):
            for rows in product(range(4), repeat=d):
                p = dict(zip(items, rows))
                try:
                    after = book.construct(old, 2, p)
                except ValueError as exc:
                    if "too many" not in str(exc) or len(set(rows)) == d:
                        raise
                    no += 1
                    continue
                if len(set(rows)) != d:
                    raise AssertionError("row capacity exceeded")
                stress.check(old, after, p)
                yes += 1
        if yes != comb(k, d) * [1, 4, 12, 24, 24][d]:
            raise AssertionError("feasible count")
        small.append(dict(leaves=k, deficit=d, accepted=yes, excluded=no))
    larger = []
    for r in (4, 6, 8, 10):
        b = comb(r, r // 2)
        cap = comb(r, r // 2 - 1)
        for d in (cap + 1, 2 * cap, 4 * cap):
            k = b + d
            old = stress.varied(k + 2, rng)
            prices = [[[rng.randrange(1000) for _ in range(4)] for _ in range(k)] for _ in range(2)]
            plan = matching.best_minimum_types(old, r, prices)
            stress.check(old, plan["rows"], plan["pivots"])
            bound = matching.check(old, r, prices, plan)
            larger.append(
                dict(
                    items=k + 2,
                    suffix=r,
                    changes=d,
                    row_limit=cap,
                    rows_used=[list(plan["pivots"].values()).count(i) for i in range(4)],
                    price=plan["cost"],
                    lower_bound=bound,
                )
            )
    return dict(small=small, larger=larger, counterexample=boundary_case())


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

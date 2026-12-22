"""Optimal unit-cost repair for every feasible even final row count.

Two anchors, at least one leaf, all four status assignments, fixed item
IDs and no generation hint. The input must have exactly four old rows.
The Python construction is checked separately from the Lean theorem.
"""

from itertools import combinations
from math import comb

import book
import receipts as R


def minimum(items, rows):
    """None means no complete binary decoder with this many rows."""
    if type(items) is not int or items < 3 or type(rows) is not int or rows < 1:
        raise ValueError("positive row count and at least three items required")
    if rows < 4:
        return None
    if rows % 2:
        raise ValueError("use an even target for the general formula")
    if rows == 4:
        return 0 if items == 3 else None
    if rows > items + 2 or items.bit_length() <= (rows - 4) // 2:
        # For even r>=2 the middle layer contains r cyclic intervals and
        # at least 2^(r/2) sets by choosing one position per disjoint pair.
        return 0
    if items > comb(rows - 1, rows // 2 - 1):
        return None
    k = items - 2
    r = rows - 4
    b = comb(r, r // 2)
    d = comb(r, r // 2 - 1)
    return max(0, 2 * (k - b), 4 * (k - b - 2 * d))


def by_bits(items, bits):
    if type(bits) is not int or bits < 0 or bits > 64:
        raise ValueError("implementation accepts 0..64 bits")
    return minimum(items, 1 << bits)


def unit_repair(old, rows):
    """Return an optimal table. Unavailable input sizes raise ValueError."""
    if type(rows) is not int or rows > 28:
        raise ValueError("table builder supports up to 28 rows")
    if (
        not isinstance(old, (tuple, list))
        or len(old) != 4
        or not all(isinstance(x, (tuple, list)) for x in old)
    ):
        raise ValueError("expected four rows")
    n = len(old[0])
    if (
        n < 3
        or any(len(x) != n or any(type(v) is not int or v not in (0, 1) for v in x) for x in old)
        or R.missing(old, R.edges(n, 2))
    ):
        raise ValueError("invalid four-row input")
    charge = minimum(n, rows)
    if charge is None:
        return None
    if rows == 4:
        return [list(x) for x in old]
    k = n - 2
    r = rows - 4
    m = r // 2
    b = comb(r, m)
    cap = comb(r, m - 1)
    size = min(k, b + 4 * cap)
    if k < b:
        # Fill unused middle slots only as needed.
        suffix = [[int(j < m)] * 2 for j in range(r)]
        for i, s in zip(range(2, n), combinations(range(r), m)):
            for j, line in enumerate(suffix):
                line.append(int(j in s) ^ old[0][i])
        return [list(x) for x in old] + suffix
    positions = {i + 2: i // cap for i in range(size - b)}
    base = book.construct([line[: size + 2] for line in old], r, positions)
    if size == k:
        return base
    # Every column in base has exactly rows/2 ones. Each complement
    # class has exactly one orientation containing the last row.
    used = {tuple(z if c[-1] else 1 - z for z in c) for c in zip(*base)}
    i = size + 2
    for support in combinations(range(rows - 1), rows // 2 - 1):
        c = tuple(int(j in support) for j in range(rows - 1)) + (1,)
        if c in used:
            continue
        flip = int(sum(c[j] != old[j][i] for j in range(4)) > 2)
        for j, x in enumerate(c):
            base[j].append(x ^ flip)
        i += 1
        if i == n:
            return base
    raise ArithmeticError("balanced columns exhausted")


def spare_repair(old, rows, spares):
    """Return physical table and new job addresses, or None if over capacity.

    Legacy reads use original addresses. The last spares leaf jobs get
    new addresses only for new receipts. Both anchors and at least one
    leaf must stay. A trusted desk must distinguish the generations.
    """
    if type(spares) is not int or spares < 0:
        raise ValueError("expected a nonnegative number of spare addresses")
    full = unit_repair(old, rows)  # validate the entire old table and full capacity
    n = len(old[0])
    if spares > n - 3:
        raise ValueError("keep at least one leaf")
    if full is None:
        return None
    if spares == 0:
        return full, list(range(n))
    cut = n - spares
    prefix = unit_repair([x[:cut] for x in old], rows)
    used = {tuple(z if c[-1] else 1 - z for z in c) for c in zip(*prefix)}
    extra = []
    for support in combinations(range(rows - 1), rows // 2 - 1):
        c = tuple(int(j in support) for j in range(rows - 1)) + (1,)
        if c not in used:
            extra.append(c)
            if len(extra) == spares:
                break
    if len(extra) != spares:
        raise ArithmeticError("balanced columns exhausted")
    table = []
    for j, line in enumerate(prefix):
        parked = list(old[j][cut:]) if j < 4 else [0] * spares
        table.append(line + parked + [c[j] for c in extra])
    return table, list(range(cut)) + list(range(n, n + spares))


def identity_directory(addresses):
    """Both literal old addresses and new aliases must recover one job."""
    n = len(addresses)
    reverse = dict(enumerate(range(n)))
    for job, address in enumerate(addresses):
        if type(address) is not int or address < 0 or reverse.setdefault(address, job) != job:
            raise ValueError("physical address has ambiguous identity")
    return reverse


def changed_readings(old, table):
    """Return old physical keys with altered reserve bits. Tables must be validated."""
    return [
        (i, code) for code, row in enumerate(old) for i, v in enumerate(row) if v != table[code][i]
    ]


def run():
    import random

    import oracle
    import stress

    rng = random.Random(68497)
    check = oracle.six_row_prices()
    if check["cheapest_by_leaf_count"] != [minimum(i, 6) for i in range(3, 11)]:
        raise AssertionError("six-row clique search disagrees")
    all_runs = []
    for rows in (4, 6, 8, 10, 12, 14):
        capacity = comb(rows - 1, rows // 2 - 1)
        r = rows - 4
        b = comb(r, r // 2)
        end = b + (4 * comb(r, r // 2 - 1) if r else 0)
        targets = (
            range(3, capacity + 1)
            if rows <= 10
            else sorted({3, capacity, b + 1, b + 2, b + 3, end + 1, end + 2, end + 3})
        )
        prices = []
        for n in targets:
            old = stress.varied(n, rng)
            after = unit_repair(old, rows)
            changes = {
                (i, s) for s, row in enumerate(old) for i, v in enumerate(row) if after[s][i] != v
            }
            if any(i < 2 for i, s in changes):
                raise AssertionError("anchor lost")
            # Independent, direct type count without enumerating new encoders.
            lost = sum(
                (old[s][a], old[s][j]) != (after[s][a], after[s][j])
                for a in (0, 1)
                for j in range(a + 1, n)
                for s in range(4)
            )
            if lost != minimum(n, rows) or len(after) != rows:
                raise AssertionError(("charge", lost, n, rows))
            masks = [sum(bit << i for i, bit in enumerate(c)) for c in zip(*after)]
            for x, y in combinations(masks, 2):
                if not (x & y and x & ~y and y & ~x and (x | y) != (1 << rows) - 1):
                    raise AssertionError("missing assignment")
            prices.append([n, lost])
        if unit_repair(stress.varied(capacity + 1, rng), rows) is not None:
            raise AssertionError("past capacity")
        all_runs.append(
            dict(
                rows=rows,
                max_items=capacity,
                free_leaves=b,
                last_linear_leaf=end,
                items_and_recall=prices,
            )
        )
    return dict(oracle_six=check, tests=all_runs)


if __name__ == "__main__":
    import json

    print(json.dumps(run(), indent=2))

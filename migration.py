"""Exact recall planner for the nine-ID, four-to-eight upgrade.

An inventory is a list of [ID a, ID b, status a, status b, cost]. Supply
exactly one cost per legacy type. Use null for a type that cannot be recalled.
No counts are estimated, no receipt is revoked and no external action is taken.
"""

import argparse
import json
from itertools import product
from pathlib import Path

from handoff import unique
from receipts import BITS, edges, encode, missing, recalls

OLD = edges(9, 2)
ALL = edges(9, 9)
TYPES = tuple((a, b, x, y) for (a, b), (x, y) in product(OLD, BITS))


def checked_table(rows):
    if (
        not isinstance(rows, list)
        or len(rows) != 4
        or any(
            not isinstance(row, (list, tuple))
            or len(row) != 9
            or any(type(b) is not int or b not in (0, 1) for b in row)
            for row in rows
        )
    ):
        raise ValueError("expected four rows of nine bits")
    if missing(rows, OLD):
        raise ValueError("input fails the old contract")
    return [tuple(r) for r in rows]


def inventory(data):
    if not isinstance(data, list):
        raise ValueError("expected an array of five-field records")
    counts = {}
    for rec in data:
        if not isinstance(rec, (list, tuple)) or len(rec) != 5:
            raise ValueError("each inventory entry has five fields")
        k, w = tuple(rec[:4]), rec[4]
        if any(type(v) is not int for v in k) or k not in TYPES or k in counts:
            raise ValueError("unknown, malformed or repeated type")
        if w is not None and (type(w) is not int or w < 0):
            raise ValueError("cost must be a nonnegative integer or null")
        counts[k] = w
    if set(counts) != set(TYPES):
        raise ValueError("missing type, do not silently assume zero")
    return counts


def repair(old, leaf, word):
    """Construct the table from Handoff.repair in proof/Repair.lean."""
    if not 2 <= leaf <= 8 or not 0 <= word <= 3:
        raise ValueError("invalid pivot")
    base = old[word]
    after = list(old)
    after[word] = tuple(bit ^ int(i == leaf) for i, bit in enumerate(base))
    masks = iter((3, 5, 9, 6, 10, 12))
    tags = [0 if i in (0, 1, leaf) else next(masks) for i in range(9)]
    after.extend(tuple(base[i] ^ ((tags[i] >> j) & 1) for i in range(9)) for j in range(4))
    return after


def solve(config):
    if not isinstance(config, dict) or set(config) != {"old", "inventory"}:
        raise ValueError("supply exactly old and inventory")
    old = checked_table(config["old"])
    weights = inventory(config["inventory"])
    options = []
    for leaf, word in product(range(2, 9), range(4)):
        keys = [(a, leaf, old[word][a], old[word][leaf]) for a in (0, 1)]
        cost = None if any(weights[k] is None for k in keys) else sum(weights[k] for k in keys)
        options.append(dict(leaf=leaf, word=word, types=keys, cost=cost))
    valid = [p for p in options if p["cost"] is not None]
    if not valid:
        return dict(
            status="infeasible at eight symbols",
            options=options,
            alternative="preserve all old rows and allow nine symbols",
        )
    best = min(valid, key=lambda p: p["cost"])
    after = repair(old, best["leaf"], best["word"])
    lost = recalls(old, after, OLD)
    if missing(after, ALL) or [x["receipt"] for x in lost] != best["types"]:
        raise RuntimeError("construction failed independent coverage or recall check")
    # Preserve existing codes for unaffected old types. The spare rows may
    # provide additional valid codes for the same type.
    code = [[a, b, x, y, encode(after, (a, b, x, y))] for a, b in ALL for x, y in BITS]
    return dict(
        status="proposal only",
        minimum=best["cost"],
        options=options,
        ties=sum(p["cost"] == best["cost"] for p in valid),
        choice=best,
        recalled=lost,
        rows=after,
        encoder=code,
        blocker="Replace or exclude every affected copy before using this decoder. "
        "A bare old symbol cannot prove which generation issued it.",
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path)
    args = p.parse_args()
    answer = solve(json.loads(args.file.read_text(), object_pairs_hook=unique))
    print(json.dumps(answer, indent=2))
    if "minimum" not in answer:
        raise SystemExit(2)


if __name__ == "__main__":
    main()

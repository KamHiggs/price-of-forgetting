"""Check the graph examples from raw bits with only the Python standard library."""

import json
import re
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from graph_checks import book, covers, fits, prices

if not __debug__:
    raise SystemExit("Use normal Python so checks are enabled.")

ROOT = Path(__file__).resolve().parent
PARTS = {"left": (4, 4, 4, 2, 2, 2, 2), "right": (4, 4, 3, 3, 3, 2, 1)}
ORDINARY = ("011001", "011010", "111000", "001011", "010011", "011100", "001110", "010110")
ANCHORS = ("001101", "010101")


def masks(name):
    # Reuse the actual Lean input. Derive every edge, triangle and witness here.
    lean = (ROOT / "proof" / "Regular.lean").read_text(encoding="utf-8")
    match = re.search(rf"def {name} : List Nat :=\s*(\[[0-9,\s]+\])", lean)
    assert match
    return json.loads(match[1])


@lru_cache(maxsize=1)
def relaxed():
    """Minimize edits inside a clique of up to eight ordinary jobs.

    Drop every anchor constraint. A column and its complement cover the
    same neighbors, so retain the cheaper orientation of every class.
    Exhaust all pairwise compatible subsets of the 32 classes, including
    unbalanced choices. No price formula is used here.
    """
    words = [f"{i:06b}" for i in range(32)]
    cost = [sum(x != y for x, y in zip(w, "0110")) for w in words]
    best = [100] * 9
    ways = [0] * 9

    def visit(todo, n, paid):
        best[n] = min(best[n], paid)
        ways[n] += 1
        if n < 8:
            for t, i in enumerate(todo):
                tail = [j for j in todo[t + 1 :] if covers(words[i], words[j])]
                visit(tail, n + 1, paid + min(cost[i], 4 - cost[i]))

    visit(range(32), 0, 0)
    return best, ways


def audit(rows, parts, palette=ORDINARY):
    colors = [j for j, size in enumerate(parts) for _ in range(size)]
    n = len(colors)
    assert len(rows) == n and all(0 <= r < 1 << n for r in rows)
    near = [{j for j in range(n) if row >> j & 1} for row in rows]
    assert all(i not in near[i] for i in range(n))
    assert all(i in near[j] for i in range(n) for j in near[i])
    edges = [(i, j) for i, j in combinations(range(n), 2) if i in near[j]]
    local = [sum(a in near[b] for a, b in combinations(ns, 2)) for ns in near]
    assert all(colors[i] != colors[j] for i, j in edges)
    piles = [[i for i in range(n) if colors[i] == c] for c in range(len(parts))]
    layers = [[p[t] for p in piles if t < len(p)] for t in range(max(parts))]
    assert sorted(i for layer in layers for i in layer) == list(range(n))
    assert all(i in near[j] for layer in layers for i, j in combinations(layer, 2))
    old = ["0011", "0101"] + ["0110"] * n
    new = list(ANCHORS) + [palette[i] for i in colors]
    legacy = book(n + 2)
    assert fits(old, legacy)
    assert fits(new, legacy + [(i + 2, j + 2) for i, j in edges])
    types, cells = prices(old, new, legacy)
    floors = [relaxed()[0][len(layer)] for layer in layers]
    assert sum(floors) == cells and 2 * cells == types
    return {
        "part_sizes": list(parts),
        "ordinary_edges": len(edges),
        "degrees": sorted(map(len, near)),
        "triangles": sum(local) // 3,
        "triangles_at_each_job_in_id_order": local,
        "ordinary_edge_list": [[i + 2, j + 2] for i, j in edges],
        "clique_partition": [[i + 2 for i in layer] for layer in layers],
        "cell_lower_bounds": floors,
        "original_codes": 4,
        "upgraded_codes": 6,
        "old_columns": old,
        "new_columns": new,
        "changed_cells": cells,
        "affected_types": types,
    }


@lru_cache(maxsize=1)
def unchanged_capacity():
    # With old prefix fixed, test all 16 possible tails in the eight-code case.
    # The search also tests columns with no balancing constraint.
    def grow(words):
        return max(
            (1 + grow([b for b in words[i + 1 :] if covers(a, b)]) for i, a in enumerate(words)),
            default=0,
        )

    return grow([f"0110{i:04b}" for i in range(16)])


def wider(record):
    legacy = book(22)
    target = legacy + [tuple(e) for e in record["ordinary_edge_list"]]
    widths = record["part_sizes"]
    colors = [j for j, size in enumerate(widths) for _ in range(size)]
    old = record["old_columns"]
    assert unchanged_capacity() == 6
    eight = ["0110" + tail for tail in ("0011", "0101", "0110", "1001", "1010", "1100")]
    eight.append("11100001")
    ten = [f"0110{i:06b}" for i in range(64) if bin(i).count("1") == 3]
    out = {}
    for width, palette in [(8, eight), (10, ten)]:
        suffix = "0011" if width == 8 else "000111"
        upgraded = [s + suffix for s in old[:2]] + [palette[i] for i in colors]
        assert fits(upgraded, target)
        types, cells = prices(old, upgraded, legacy)
        floor = (
            sum(max(0, len(layer) - 6) for layer in record["clique_partition"]) if width == 8 else 0
        )
        assert types == 2 * cells and cells == floor
        out[str(width)] = {
            "changed_cells": cells,
            "affected_types": types,
            "new_columns": upgraded,
        }
    return out


def run():
    lower, ways = relaxed()
    assert lower == [0, 0, 0, 1, 2, 3, 4, 6, 8]
    result = {
        "model": "4 to 6, 8 or 10 codes, two anchors, stable IDs, no version field",
        "columns": "by job ID from 0, bits in increasing code order",
        "relaxed_clique_min_cells_by_size": lower,
        "compatible_column_class_subsets_by_size": ways,
    }
    for key, parts in PARTS.items():
        record = audit(masks(key), parts)
        assert record["degrees"] == [14] * 20
        assert record["ordinary_edges"] == 140 and record["triangles"] == 424
        assert record["changed_cells"] == (14 if key == "left" else 13)
        record["wider"] = wider(record)
        assert record["wider"]["8"]["changed_cells"] == (2 if key == "left" else 1)
        ns = [{j for j in range(20) if mask >> j & 1} for mask in masks(key)]
        assert not any(
            all(j not in ns[i] for i, j in combinations(xs, 2)) for xs in combinations(range(20), 5)
        )
        result[key] = record
    field = "triangles_at_each_job_in_id_order"
    assert sorted(result["left"][field]) == sorted(result["right"][field])
    return result


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

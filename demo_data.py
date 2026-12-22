"""Regenerate the frozen example inputs. Printed output is deterministic."""

import json
from pathlib import Path

from migration import TYPES
from receipts import greedy
from scenarios import cases


def examples():
    weights = {k: 11 + (i * 17) % 41 for i, k in enumerate(TYPES)}
    weights[0, 6, 1, 1] = 1
    weights[1, 6, 0, 1] = 2
    weights[0, 3, 0, 0] = None
    yield "inventory.json", dict(old=greedy(9, 1), inventory=[[*k, w] for k, w in weights.items()])
    yield "two-rolls.json", next(cases())
    yield "unsafe.json", dict(left={"A": 0, "B": 0}, right={"A+": 0, "B-": 0})


if __name__ == "__main__":
    for name, data in examples():
        (Path(__file__).parent / "examples" / name).write_text(json.dumps(data, indent=2) + "\n")

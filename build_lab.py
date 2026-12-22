"""Assemble the offline reader from checked, synthetic data only."""

import json
from pathlib import Path

import migration as M
import receipts as R
import study

ROOT = Path(__file__).resolve().parent


def data():
    results = json.loads((ROOT / "results/study.json").read_text(encoding="utf-8"))
    config = json.loads((ROOT / "examples/inventory.json").read_text(encoding="utf-8"))
    plan = M.solve(config)
    rates = M.inventory(config["inventory"])
    options = []
    for row in plan["options"]:
        table = M.repair(config["old"], row["leaf"], row["word"])
        if R.missing(table, M.ALL):
            raise ValueError("incomplete migration")
        recalled = R.recalls(config["old"], table, M.OLD)
        if [x["receipt"] for x in recalled] != row["types"]:
            raise ValueError("unexpected migration")
        options.append(
            dict(
                leaf=row["leaf"],
                word=row["word"],
                cost=row["cost"],
                price=[rates[x["receipt"]] for x in recalled],
                targets=[x["new"] for x in recalled],
            )
        )
    w = results["example"]["witness"]
    selected = w["selected_id"]
    replacement = plan["recalled"][0]["new"]
    seq = [(), study.EVENTS[:1], study.EVENTS[:2], study.EVENTS[:2]]
    story = []
    for step, trace in enumerate(seq):
        row = replacement if step == 3 else w["word"]
        correct = study.decode(plan["rows"] if step == 3 else config["old"], row, selected, trace)
        stale = study.decode(plan["rows"], row, selected, trace)
        story.append(dict(word=row, expected=correct, actual=stale))
    curve = json.loads((ROOT / "results/curve.json").read_text(encoding="utf-8"))
    eight = next(test for test in curve["tests"] if test["rows"] == 8)
    return dict(
        curve=dict(eight["items_and_recall"]),
        story=story,
        selected=selected,
        options=options,
        growth=results["growth"],
        tables={
            str(t["symbols"]): t
            for t in results["tables"]
            if t["name"] in ("locked", "reissue", "six", "seven")
        },
    )


def render():
    value = json.dumps(data(), ensure_ascii=True, separators=(",", ":")).replace("<", r"\u003c")
    return (ROOT / "ui/lab.template.html").read_text(encoding="utf-8").replace("__LAB__", value)


if __name__ == "__main__":
    (ROOT / "lab.html").write_text(render(), encoding="utf-8")

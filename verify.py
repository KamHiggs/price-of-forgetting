"""Offline reproducibility check. No download, package manager, or existing oleans."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import certify
import curve
import migration
import outer
import quote
import stress
import study
from demo_data import examples

ROOT = Path(__file__).resolve().parent
LOCKS = {
    "docs/READINGS.md": "f21fae996c72aeb104a58fed589ac510f792aa96f34152edcab6cd2c617dc71b",
    "docs/ROUTING.md": "fd4a352d87929d4ead1a20d07d7deb14a5cea46dbc725ec1a1b0c5bc9cb91290",
    "docs/ALIAS.md": "facefd3a15c0bf2ea28b9405aa1d50d068304a61f6e0a5a0ccb7f494b62981ea",
    "docs/SATURATION.md": "ed114fdd07b0a06d328a3fa62123a9a10a66c06eaaa6aa6c8d16cf0b9a7d8f16",
    "PROTOCOL.md": "4db6f510d5c6f57d4f2b986424d9a1d35e1239b353f9dba5e0e46f81aa5b4a77",
    "docs/EXTENSION.md": "b32234fa4f34d0e19f0b46bce87b9f9400352033479ded8c893211965d3ddece",
    "docs/ROW_CAP.md": "265de86259e0bd2af88a3fda26769e278b71174cae08d0ca2a2330d37212b370",
}
MODULES = (
    "Forgetting",
    "Repair",
    "Plan",
    "Chains",
    "Family",
    "Frontier",
    "Billing",
    "Example",
    "Frontier9",
    "Slots",
    "Optimum",
    "Boundary",
    "Meaning",
    "Prism",
    "Saturation",
    "Completion",
    "Curve",
    "Width",
    "Alias",
    "Routing",
    "Readings",
    "Review",
    "Defense",
    "Packing",
    "Palette",
    "Layers",
    "Parts",
    "Pairs",
    "Regular",
    "Copies",
    "Deletion",
    "GraphReview",
    "PriceOfForgetting",
)


def require(test, note):
    if not test:
        raise SystemExit("FAILED: " + note)


def same(path, value):
    stored = (ROOT / path).read_bytes()
    require(stored == value.encode("utf-8"), "regeneration mismatch for " + str(path))


def python_checks():
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    require(unittest.TextTestRunner(verbosity=1).run(suite).wasSuccessful(), "unit checks")
    for name, obj in examples():
        same("examples/" + name, json.dumps(obj, indent=2) + "\n")
    for name, module in (("study", study), ("scaling", stress), ("outer", outer), ("curve", curve)):
        obj = module.run()
        same("results/" + name + ".json", json.dumps(obj, indent=2) + "\n")
        print("Reproduced", name, flush=True)
    cfg = dict(examples())["inventory.json"]
    same("proof/Example.lean", certify.certificate(cfg, migration.solve(cfg)))
    import draw
    import seven
    import twins

    same("docs/twins.svg", draw.render())
    same("results/twins.json", json.dumps(twins.run(), indent=2) + "\n")
    same("results/seven.json", json.dumps(seven.run(), indent=2) + "\n")
    print("Reproduced both regular targets and all 2,097,152 seven-job targets.", flush=True)
    import build_lab

    same("lab.html", build_lab.render())
    print("Reproduced examples, Lean instance and offline lab.", flush=True)


def lean_checks():
    exe = shutil.which("lean")
    require(exe, "Lean 4.24.0 must already be installed. Use --python-only for a partial check.")
    exe = os.path.abspath(exe)
    env = {**os.environ, "ELAN_TOOLCHAIN": "leanprover/lean4:v4.24.0"}
    version = subprocess.check_output([exe, "--version"], cwd=ROOT, env=env, text=True)
    require("version 4.24.0," in version, "use pinned Lean 4.24.0")
    print(version.strip(), flush=True)
    src = ROOT / "proof"
    require({f.stem for f in src.glob("*.lean")} == set(MODULES), "proof module inventory")
    with tempfile.TemporaryDirectory(prefix="handoff-proof-") as stage:
        tmp = Path(stage)
        env["LEAN_PATH"] = stage

        def invoke(name, emit=False, reject_at=None):
            args = [exe] + (["-o", name + ".olean"] if emit else []) + [name + ".lean"]
            cp = subprocess.run(
                args,
                cwd=tmp,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=300,
            )
            if reject_at is not None:
                require(
                    cp.returncode == 1
                    and (name + ".lean:" + str(reject_at) + ":") in cp.stdout
                    and "error:" in cp.stdout
                    and "is false" in cp.stdout,
                    "unexpected rejection or accepted bad proposal: "
                    + name
                    + " "
                    + cp.stdout[:500],
                )
                print("Rejected control", name, flush=True)
            else:
                require(
                    cp.returncode == 0 and "warning:" not in cp.stdout,
                    name + " failed or warned: " + cp.stdout[:900],
                )
            return cp.stdout

        names = []
        for module in MODULES:
            source = (src / (module + ".lean")).read_text(encoding="utf-8")
            require(
                not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|extern)\b", source),
                "unexpected escape hatch in " + module,
            )
            scope = re.findall(r"^namespace (\w+)", source, re.M)
            for th in re.findall(r"^theorem (\w+)", source, re.M):
                require(len(set(scope)) == 1, "update scope extraction for " + module)
                names.append(scope[0] + "." + th)
            (tmp / (module + ".lean")).write_text(source, encoding="utf-8")
            result = invoke(module, emit=True)
            if module == "GraphReview":
                same("docs/GRAPH_AUDIT.txt", result)
            print("Checked", module, flush=True)
        audit = "import PriceOfForgetting\n" + "".join("#print axioms " + x + "\n" for x in names)
        (tmp / "Audit.lean").write_text(audit)
        out = invoke("Audit")
        seen = set()
        for name in names:
            m = re.search(
                "'"
                + re.escape(name)
                + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                out,
            )
            require(m, "missing axiom report for " + name)
            if m[1]:
                seen.update(x.strip() for x in m[1].split(","))
        require(
            seen <= {"Classical.choice", "propext", "Quot.sound"}, "unexpected axioms " + str(seen)
        )
        print(
            "Audited",
            len(names),
            "named theorems. Dependencies:",
            ", ".join(sorted(seen)),
            flush=True,
        )
        cfg = dict(examples())["inventory.json"]
        best = migration.solve(cfg)
        for name, extra, proof in (
            ("WrongPrice", {"minimum": 2}, 1),
            ("BrokenTable", {"rows": [[0] * 9] * 8}, 0),
            ("Costly", {"rows": migration.repair(cfg["old"], 8, 0), "minimum": 56}, 2),
        ):
            text = certify.certificate(cfg, {**best, **extra})
            (tmp / (name + ".lean")).write_text(text, encoding="utf-8")
            lines = [
                i
                for i, line in enumerate(text.splitlines(), 1)
                if line.strip().endswith("decide +kernel")
            ]
            invoke(name, reject_at=lines[-3 + proof])
        for items, bits in (
            (3, 2),
            (4, 2),
            (5, 0),
            (9, 3),
            (24, 3),
            (25, 3),
            (35, 3),
            (36, 3),
            (1716, 4),
        ):
            output = quote.quote(items, bits)
            statement = quote.statement(items, bits, output["minimum_types"])
            (tmp / "Quote.lean").write_text(statement, encoding="utf-8")
            invoke("Quote")
        wrong = quote.statement(25, 3, 35)
        expected = next(
            i for i, s in enumerate(wrong.splitlines(), 1) if s.strip() == "decide +kernel"
        )
        (tmp / "WrongBudget.lean").write_text(wrong, encoding="utf-8")
        invoke("WrongBudget", reject_at=expected)
        print("Checked nine generated width certificates.", flush=True)
        for items, bits, spares in [(9, 3, 1), (25, 3, 7), (25, 3, 8), (36, 3, 28), (1716, 4, 1)]:
            fee = quote.quote(items, bits, spares)["minimum_types"]
            text = quote.spare_statement(items, bits, spares, fee)
            (tmp / "SpareQuote.lean").write_text(text, encoding="utf-8")
            invoke("SpareQuote")
        bad = quote.spare_statement(25, 3, 7, 19)
        line = next(i for i, s in enumerate(bad.splitlines(), 1) if "have expected :" in s)
        (tmp / "WrongSparePrice.lean").write_text(bad, encoding="utf-8")
        invoke("WrongSparePrice", reject_at=line)
        print("Checked five generated spare-ID certificates.", flush=True)
        false = """import Review
example : Upgrade.price (24-1-7) 2 ≤ 2*9 := by decide +kernel
"""
        (tmp / "NineReadings.lean").write_text(false, encoding="utf-8")
        invoke("NineReadings", reject_at=2)
        alternate = deepcopy(cfg)
        alternate["inventory"][-1][4] = None
        for w in alternate["inventory"]:
            if w[:2] == [0, 6]:
                w[4] = None
        plan = migration.solve(alternate)
        require(plan["minimum"] != 3, "different inventory has no effect")
        (tmp / "Alternate.lean").write_text(certify.certificate(alternate, plan), encoding="utf-8")
        invoke("Alternate")
        print("Checked a second inventory with newly protected receipts.", flush=True)
        for name, false_claim in (
            ("Underpay", "Palette.bill Pairs.a 21 1 ≤ 13"),
            ("WrongEdge", "Regular.bit Regular.left 0 1 = true"),
            ("MissingClique", "Regular.bit Regular.left 0 4 = false"),
            ("Overstate", "Palette.bill Pairs.b 21 1 = 14"),
        ):
            text = f"import GraphReview\nexample : {false_claim} := by decide +kernel\n"
            (tmp / (name + ".lean")).write_text(text, encoding="utf-8")
            invoke(name, reject_at=2)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--python-only", action="store_true")
    mode.add_argument("--lean-only", action="store_true")
    args = p.parse_args()
    for path, h in LOCKS.items():
        require(
            hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == h, "changed protocol " + path
        )
    if not args.lean_only:
        python_checks()
    if not args.python_only:
        lean_checks()
    print(
        "PASS (Python only)"
        if args.python_only
        else "PASS (Lean only)"
        if args.lean_only
        else "PASS (full)"
    )

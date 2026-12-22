import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Interfaces(unittest.TestCase):
    def invoke(self, *args, code=0):
        proc = subprocess.run(
            [sys.executable, "-B", *args], cwd=ROOT, text=True, capture_output=True, timeout=30
        )
        self.assertEqual(proc.returncode, code, proc.stderr)
        return proc.stdout

    def test_numeric_and_lean_quotes(self):
        for n, y in [(8, 0), (9, 2), (25, 36), (35, 76), (36, None)]:
            data = json.loads(self.invoke("quote.py", str(n), "3"))
            self.assertEqual(data["minimum_types"], y)
        self.assertIn("theorem exact_minimum", self.invoke("quote.py", "25", "3", "--lean"))
        self.invoke("quote.py", "4", "99999999", code=2)

    def test_extra_addresses(self):
        for n, p, val, width in [(9, 1, 0, 4), (25, 7, 20, 5), (25, 8, 18, 6), (36, 28, None, 6)]:
            args = ("quote.py", str(n), "3", "--spares", str(p))
            data = json.loads(self.invoke(*args))
            self.assertEqual((data["minimum_types"], data["address_bits"]), (val, width))
            self.assertEqual(data["minimum_changed_readings"], None if val is None else val // 2)
            self.assertTrue(data["requires_generation_aware_issuer"])
            self.assertIn("theorem with_spares", self.invoke(*args, "--lean"))
        for p in ("-1", "23"):
            self.invoke("quote.py", "25", "3", "--spares", p, code=2)
        self.invoke("quote.py", "25", "5", "--spares", "7", "--lean", code=2)

    def test_offline_tools(self):
        data = json.loads(self.invoke("migration.py", "examples/inventory.json"))
        self.assertEqual(data["minimum"], 3)
        lean = self.invoke("certify.py", "examples/inventory.json")
        self.assertEqual(lean, (ROOT / "proof/Example.lean").read_text(encoding="utf-8"))
        data = json.loads(self.invoke("handoff.py", "examples/two-rolls.json"))
        self.assertEqual(data["joint_bits"], 1)
        data = json.loads(
            self.invoke(
                "handoff.py", "examples/two-rolls.json", "--check", "examples/unsafe.json", code=1
            )
        )
        self.assertFalse(data["safe"])
        self.assertEqual(len(data["counterexample"]["trace"]), 2)

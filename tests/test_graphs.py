"""Deliberately damage each side of an optimality certificate."""

import contextlib
import io
import unittest

import graph_checks
import twins


class GraphTests(unittest.TestCase):
    def test_original_checks(self):
        with contextlib.redirect_stdout(io.StringIO()):
            graph_checks.one_missing_pair()
            graph_checks.old_graph_changes()
            graph_checks.triangle_costs()

    def test_non_edge_in_a_claimed_clique(self):
        rows = twins.masks("left")
        self.assertTrue(rows[0] & 16)
        rows[0] ^= 16
        rows[4] ^= 1
        with self.assertRaises(AssertionError):
            twins.audit(rows, twins.PARTS["left"])

    def test_same_pattern_on_required_edge(self):
        rows = twins.masks("right")
        self.assertFalse(rows[0] & 2)
        rows[0] |= 2
        rows[1] |= 1
        with self.assertRaises(AssertionError):
            twins.audit(rows, twins.PARTS["right"])

    def test_valid_but_more_expensive_orientation(self):
        # Complementing the first ordinary column preserves every pair.
        # It changes four old cells, so equality with the lower bound must fail.
        bad = ("100110",) + twins.ORDINARY[1:]
        with self.assertRaises(AssertionError):
            twins.audit(twins.masks("left"), twins.PARTS["left"], bad)

    def test_repeated_pattern(self):
        bad = (twins.ORDINARY[1],) + twins.ORDINARY[1:]
        with self.assertRaises(AssertionError):
            twins.audit(twins.masks("right"), twins.PARTS["right"], bad)

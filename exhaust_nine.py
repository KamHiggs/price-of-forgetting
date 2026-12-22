"""Supplemental finite check. Run at repository root.
Enumerate valid tables by all four anchor-pair permutations and all choices
among the independently computed eligible binary columns of length four.
"""

import itertools as it
import json
import curve

if not __debug__:
    raise SystemExit("Use a standard interpreter with checks enabled")
pairs = set(it.product((0, 1), repeat=2))
count = 0
bills = {6: [12, 8, 6, 4, 2, 0, 0], 8: [2, 0, 0, 0, 0, 0, 0]}
tested = 0
for spine in it.permutations(sorted(pairs)):
    a, b = zip(*spine)
    eligible = [
        col
        for col in it.product((0, 1), repeat=4)
        if set(zip(a, col)) == pairs and set(zip(b, col)) == pairs
    ]
    assert len(eligible) == 2
    for others in it.product(eligible, repeat=7):
        old = list(zip(a, b, *others))
        count += 1
        for r, values in bills.items():
            for p, required in enumerate(values):
                table, ids = curve.spare_repair(old, r, p)
                assert len(table) == r and all(len(row) == 9 + p for row in table)
                assert ids == list(range(9 - p)) + list(range(9, 9 + p))
                actual = sum(
                    (old[s][i], old[s][j]) != (table[s][i], table[s][j])
                    for s in range(4)
                    for i in range(2)
                    for j in range(i + 1, 9)
                )
                assert actual == required, (old, r, p, actual)
                changed = [(i, s) for i in range(9) for s in range(4) if table[s][i] != old[s][i]]
                assert 2 * len(changed) == required
                assert set(changed) == set(curve.changed_readings(old, table))
                directory = curve.identity_directory(ids)
                assert all(directory[i] == directory[ids[i]] == i for i in range(9))
                cols = list(zip(*table))
                for x, y in it.combinations(ids, 2):
                    assert set(zip(cols[x], cols[y])) == pairs, (old, r, p, x, y)
                tested += 1
assert count == 3072 and tested == 43008
print(
    json.dumps(
        dict(
            original_tables=count,
            upgrades=tested,
            all_pair_checks=tested * 36,
            original_type_checks=tested * 60,
            original_reading_checks=tested * 36,
            charges_by_spare_count_0_to_6=bills,
        )
    )
)

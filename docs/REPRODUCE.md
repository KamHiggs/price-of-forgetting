# Reproduce the results

Run commands at the repository root. The release was checked on Apple silicon using Python 3.13.9, with a separate Python-only run on the system Python 3.9.6. Core experiments and numeric quotes use the standard library. Use a UTF-8 locale. There is no model, provider account, Mathlib, solver service or data download.

## Main check

Install the [pinned Lean 4.24.0 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.24.0) separately if needed. Verify that `lean --version` reports 4.24.0 **before** disconnecting. Toolchain managers such as Elan may download a missing version automatically. A standalone binary directory on PATH also works.

```sh
python3 -B verify.py
```

The verifier checks the protocol files against recorded hashes, runs 24 test methods and regenerates the four JSON result files, examples, offline HTML and example Lean instance. It compiles all 23 Lean sources into a fresh temporary directory in dependency order. It does not use previous proof artifacts. It requests axiom reports for every named theorem in these sources, checks the allowed set, checks additional generated cases and requires six invalid proposals to fail on the designated lines. A successful run ends with `PASS (full)`.

```sh
python3 -B verify.py --python-only
python3 -B verify.py --lean-only
lake build
lake env lean proof/Review.lean
```

The first two commands declare partial checks. Lake builds the library and does not run the Python checks or challenge certificates. The library entry point is [PriceOfForgetting.lean](../proof/PriceOfForgetting.lean). The audit permits Lean's usual `propext`, `Quot.sound` and `Classical.choice`. Proofs include kernel-evaluated finite checks. No user axiom, proof hole, `native_decide` or remote service is used.

[Review.lean](../proof/Review.lean) prints the definitions and both sets of theorem signatures. It constructs valid inputs and checks that budgets (36, 18) and (20, 10) suffice in the two 25-job settings. With seven spares, (19, 10) and (20, 9) fail. The generated `quote.py --lean` certificates below check report-type budgets only. Readings are covered by the separate joint theorem. Run `python3 -B exhaust_nine.py` to check the constructor and identity directory on all 3,072 nine-job starting tables.

The [public workflow](../.github/workflows/verify.yml) fetches the pushed main commit, checks the pinned Linux Lean distribution against its SHA-256 digest and runs these checks on Ubuntu. The browser and PDF checks remain separate.

## Verify your own bit budget

```sh
python3 -B quote.py 25 3
python3 -B quote.py 25 3 --lean > Quote.lean
lake build
lake env lean Quote.lean
```

The first number is the total job count including the two anchors. The second is the number of bits in the code field. For this example there are 188 old types, of which at least 36 must be replaced. The generated statement proves that 36 is sufficient and 35 is impossible for **any** valid original table of that size. Try `36 3` to get an impossibility statement. Numeric quotes accept 0 to 64 bits, generated proof instances 0 to 4 and up to one billion items. These are implementation limits. The theorem has no such size cap.

The code generator is outside the trusted proof. Read the statement, especially the job count, bit count and budget, before accepting a certificate. For a direct compiler invocation without Lake, see how [verify.py](../verify.py) stages the proof files.

### Check the trade with extra addresses

The optional `--spares` parameter changes the rule for new issues. The issuer must distinguish new receipts from old ones. The last named noncentral jobs receive new addresses for new issues. Every old address remains readable. After `lake build`, try these commands.

```sh
python3 -B quote.py 25 3 --spares 7
python3 -B quote.py 25 3 --spares 7 --lean > Address.lean
lake env lean Address.lean
```

The threshold drops from 36 to 20 and the address still fits in five bits. The generated statement covers every budget limit, every valid original table of that size and arbitrary maps from new jobs into the address pool. It certifies the optimal cost. The constructor specifically reassigns the final jobs. The generator accepts three or four code bits for this variant. The numeric command reports the theoretical minimum address width for a contiguous range without reserved IDs. To build a physical table and a list of addresses for new issues, use `curve.spare_repair(old, rows=8, spares=7)` with a valid 25-job original array.

For a supplemental exhaustive test, run `python3 -B exhaust_nine.py` separately. It checks all 3,072 original nine-job tables across 14 configurations each. The expected numbers are in [Results](RESULTS.md#enumerating-every-four-row-nine-job-input).

## Price a specific nine-job upgrade

```sh
python3 -B migration.py examples/inventory.json
python3 -B certify.py examples/inventory.json > MyInstance.lean
lake env lean MyInstance.lean
```

The input contains `old`, exactly four rows of nine binary integers, and `inventory`, an array with 60 entries. Each is `[first_id, second_id, first_status, second_status, cost]`. Use ascending IDs, status 0 or 1, a nonnegative integer cost or `null` for protection. Missing values, duplicates and unknown types are errors. Use a copy of the example and change the costs to test a new instance. The proposal lists eligible locations, replacement codes and a new encoder. Exit 2 indicates malformed CLI arguments or an infeasible protected inventory. Invalid data also causes a nonzero exit. No receipt is ever modified.

The printed Lean instance includes the costs, the original table and the proposed decoder. In the row masks, item zero is the least significant bit. Check these parameters against the intended inventory. `Billing.optimal` proves coverage, the declared cost and a lower bound against every eight-row table that respects the rates. It does not check the Python CLI, the origin of inventory values or whether old copies were actually retrieved.

## Find a failed handoff

```sh
python3 -B handoff.py examples/two-rolls.json
python3 -B handoff.py examples/two-rolls.json --check examples/unsafe.json
```

The second command intentionally exits 1 and prints two feasible inputs, identical messages and the shortest distinguishing sequence. A case has a list of event names, a horizon of zero to three, and at most five observation symbols per desk. Each feasible world supplies one output per event prefix, ordered first by length, then Cartesian product in the event list's order. Include the empty trace. The witness concerns only the supplied contract.

## Regenerate optional assets

The checked-in [lab](../lab.html) can be opened as a file. `python3 -B build_lab.py` rebuilds it from the template, inventory and results. It has no remote assets. The optional [browser check](../tests/lab.cjs) needs Node, an existing `playwright-core` installation resolvable by Node, and a local Chrome or Chromium binary.

```sh
CHROME_BIN="/path/to/Chromium" node tests/lab.cjs
```

Set `SHOTS` to a local folder to retain browser images. Browser screenshots can vary with fonts and browser versions. The PDF generator is also optional and requires ReportLab 4.4.10. Run `python3 -B paper/render.py` in an environment where it is already installed. The verifier does not fetch or test these optional dependencies.

## Verification boundaries

The theorem checks the formal statement with its hypotheses. Reproducibility checks protect against accidental drift, not coordinated edits to both a claim and its tests. Have another reader compare the formal definitions and generated parameters with the intended application. Real deployments need a separate process to identify outstanding copies and enforce retirements, trusted versioning and review of business semantics.

## Graph extension

To regenerate the [graph paper](graph-note.pdf) separately, use `python3 paper/graphs.py path/to/note.pdf` with ReportLab 4.4.10. The PDF renderer reads the stored tables. The core checks need no external Python packages.

```sh
python3 -B twins.py
python3 -B graph_checks.py
python3 -B seven.py
lake build
lake env lean proof/GraphReview.lean
```

* [twins.py](../twins.py) reads the literal [Lean masks](../proof/Regular.lean). It checks all required pairs and prices from raw bits on one representative starting table. At six codes the lower check discards anchor constraints and enumerates compatible sets of columns up to complement, charging the cheaper orientation of each class. At eight codes it checks the maximum compatible untouched set across all 16 tails. At ten codes the witness costs zero. Compare [the emitted tables and edge lists](../results/twins.json). For the two 20-job graphs, a failed search for any independent set of size five also checks the independence upper bound.
* [graph_checks.py](../graph_checks.py) includes changed initial graphs, one missing target pair and all 32,768 labeled graphs on six ordinary jobs. [seven.py](../seven.py) separately tests seven ordinary jobs, two anchors and six codes. It compares a relaxed lower calculation (a touched job can handle any edge) with feasible decoder columns assigned to set partitions. Both allow all subgraphs through a downward pass over masks. Only the seven-clique leaves a gap. The independent enumeration of compatible columns closes it. [Histogram](../results/seven.json).
* These calculations share the input graphs and some Python helper functions. They provide computational checks separate from Lean. The exhaustive sweeps use one old table per size. They do not enumerate all possible upgraded tables.
* `verify.py` runs the above, regenerates [the figure](twins.svg) from [draw.py](../draw.py) and compares the saved Lean output. It also requires Lean to reject an understated allowance, an overstated allowance and two incorrect edge claims. The Python tests deliberately corrupt a clique, an independent group, a pattern assignment and a feasible table's cost. The original lab and PDF cover the earlier complete-target problem. The [graph note](GRAPH.md) covers the extension.

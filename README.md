# The Price of Forgetting

[![Verify Lean and examples](https://github.com/KamHiggs/price-of-forgetting/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/KamHiggs/price-of-forgetting/actions/workflows/verify.yml)

**Two networks match on jobs, connections per job and local triangle counts. Why does one upgrade force twice as many changes?**

Kamden Higgs · Higgs AI Research · [v0.2.0 research prerelease](https://github.com/KamHiggs/price-of-forgetting/releases/tag/v0.2.0) · Lean 4.24.0

[Cite v0.2.0 on Zenodo](https://doi.org/10.5281/zenodo.25538947) · [Kamden Higgs on ORCID](https://orcid.org/0009-0008-4644-6274) · [Reuse terms for this release](LICENSES.txt)

Version 0.2.0 uses MIT for the software and Lean proofs and CC BY 4.0 for the research notes, documentation, figures and data. The DOI identifies the software prerelease.

[Three-page paper](docs/graph-note.pdf) · [Proof by hand](docs/GRAPH.md) · [Find each theorem](docs/BLUEPRINT.md) · [Inspect Lean output](docs/GRAPH_AUDIT.txt) · [Reproduce](docs/REPRODUCE.md) · [Try the original offline lab](https://github.com/KamHiggs/price-of-forgetting/releases/download/v0.1.0/lab.html)

An old system has **four numeric codes**. A sender must encode two yes/no answers so that a receiver can read either one. Two central jobs pair with one another and with each of 20 ordinary jobs. We keep those pairings and add 140 pairings among the ordinary jobs. IDs stay fixed. There is no version field.

Give the upgrade **all eight three-bit codes**. Every ordinary job has 14 new neighbors in both designs. Both have 424 triangles, the same sorted per-job triangle counts and the same minimum of seven colors. Yet the best possible upgrades change **two old readings versus one**, or **four old report types versus two**.

[![A needs two edits and B needs one. Rows are cliques. The seventh job in a row requires an edit.](docs/twins.svg)](docs/GRAPH.md)

**Why?** Only six distinct patterns in a group of mutually paired jobs can keep all four old answers. A has two disjoint groups of seven. B needs just one such group in its certificate. The [explicit tables](results/twins.json) attain both lower bounds. Each changed ordinary reading affects its two old anchor pairings.

| Usable codes | Minimum changed readings in A | In B | What it tests |
|---|---:|---:|---|
| 6 | 14 | 13 | A simple deletion count predicts 12 for both and misses both |
| **8** | **2** | **1** | One extra forced edit doubles the smaller cost |
| 10 | 0 | 0 | Both upgrades can preserve every old reading |

Replace every ordinary job with n independent copies and the entries multiply by n. [Lean checks the family](proof/Copies.lean) for **every** positive n and every valid four-row starting table. The ratio at eight codes stays two. The difference is n out of 80n + 8 old readings. These are counts within a constructed example. They do not estimate financial losses.

### What generalizes

* [Exact prices for complete multipartite targets](proof/Parts.lean) and more generally any target with [matching cliques and colors](proof/Layers.lean) within capacity.
* [A preservation criterion](proof/Defense.lean) for paired columns with the stated structure and [a small-change optimum](proof/Deletion.lean). A five-cycle explains why clique bounds alone can fail.
* [Two independent checks](docs/REPRODUCE.md#graph-extension) using raw bits and a sweep of all 2,097,152 labeled seven-job graphs for a fixed old book. [Related work](docs/RELATED.md#graph-extension) situates the claim in graph covering arrays and cost coloring. A universal price formula for arbitrary added graphs remains open here.

**Research status.** AI-assisted, with explicit assumptions and counterexamples. No independent peer review or priority claim. [Defend the assumptions](docs/DEFENSE.md) · [Review the proof boundaries](docs/BLUEPRINT.md#evidence-levels)

## What the original experiment asks

[Read the v0.1 paper](docs/research-note.pdf) · [Original Lean statements](proof/Review.lean) · [Preserved v0.1.0 release](https://github.com/KamHiggs/price-of-forgetting/releases/tag/v0.1.0)

A release is marked ready. Someone withdraws the primary report, then the backup. The old decoder still sees a reserve check. The new one says to hold the job. Both received the same **job 6, code 2**. Which meaning was lost?

[![The same ID and code yield Ready and Hold after both reports are withdrawn.](docs/receipt.png)](https://github.com/KamHiggs/price-of-forgetting/releases/download/v0.1.0/lab.html)

Save the [offline lab](https://github.com/KamHiggs/price-of-forgetting/releases/download/v0.1.0/lab.html), open the file in your browser and withdraw both reports. Reissue the receipt, protect job 6 in the planner, then try the two sliders in section 05. The lab runs offline, with no account or model.

**Why check this before an upgrade?** A test that replays only today’s answer will miss this failure. Withdraw the evidence that currently supports the answer and replay the same record. Here we can prove exactly how many old meanings are at risk, then build a repair that reaches that limit.

## What seven spare addresses buy

Start with the smallest possible codebook, **four codes**. A sender reports two yes/no statuses for an allowed job pair. Originally every pair involves at least one of two central jobs. The receiver selects one job. The sender must choose a code that works for either choice. Now allow every pair and eight codes. There is no version tag.

With 25 jobs, the existing five-bit address field can hold 32 IDs. What if we use the seven spare IDs for new records of selected jobs?

| Optimal plan | Old report types affected, out of 188 | Old ID-and-code readings changed, out of 100 |
| --- | ---: | ---: |
| Keep each address fixed | 36 | 18 |
| Use seven additional addresses | 20 | 10 |

[Lean checks both minima together](proof/Review.lean). Even if every job can move for new issues, [no job-only address map can beat the second row](proof/Readings.lean). A simple plan reaches it while preserving job identity via a shared directory. The address field stays at five bits and the **upgraded** code field stays at three in both plans.

The issuer must reliably distinguish new issues. A new report sent to an old address can silently give the wrong answer. If a trustworthy version field already exists, keeping two decoders can preserve every old reading. This study counts changes to meanings. It does not measure copies, dollars, traffic or migration work.

## Two different things can break

In the nine-job [worked example](docs/RESULTS.md#one-cell-two-reports), two different upstream reports use code 2.

| Original pair | Reserve bits | Job selected by the receiver | After both withdrawals |
| --- | --- | --- | --- |
| Jobs 0 and 6 | 1, 1 | 0 | Still ready |
| Jobs 1 and 6 | 0, 1 | 1 | Still on hold |
| Either pair above | As above | 6 | Ready becomes hold |

Both **report types** need a new code if either job can still be selected. Only **one stored reading** changes if the job was fixed when the receipt was stored. It is the key `(6, 2)`. Code 4 restores both reports in this plan. Every outstanding copy that could use the broken reading needs a remedy. The number of copies is unknown.

## The complete-target formula

The old graph consists of triangles sharing one edge. It has two adjacent central jobs and $k\geq 1$ other jobs, each connected to both. The target is the complete graph on the same jobs. Every pair must support all four status assignments. The four old rows are an essential assumption.

For an even final row count $N=4+2m$ with $m\geq 1$, let $B=\binom{2m}{m}$ and $D=\binom{2m}{m-1}$. A plan exists exactly when $k+2\leq\binom{N-1}{N/2-1}$. The minimum number of affected pair-row types with stable IDs is

$$
P(k,m)=\max\{0,\;2(k-B),\;4(k-B-2D)\}.
$$

Given $0\leq p\leq k-1$ extra addresses for new job-only assignments, the minimum becomes $P(k-p,m)$. The minimum number of changed old decoder cells is exactly half that value. **One plan attains both.** Capacity still counts all jobs. The joint theorem is [Readings.joint](proof/Readings.lean). [Width.lean](proof/Width.lean) also handles smaller fixed-width budgets for the original objective.

For nine jobs the exact pair-type costs at 9, 8, 7 and 6 codes are 0, 2, 8 and 12. Five codes cannot work. Separate proofs cover the odd cases here. With eight codes and one spare ID all 60 old types can survive.

The classical capacity result is known. The candidate contribution is the exact price of preserving old pair-row readings under this particular expansion. Priority is open. [Proof map](docs/THEORY.md) · [Related work](docs/RELATED.md) · [Counterexamples](docs/RESULTS.md)

## Run it

Python 3.9+ requires only its standard library for the planner and tests. Full verification also requires a locally installed Lean 4.24.0 matching [lean-toolchain](lean-toolchain). There is no Mathlib dependency. Preinstall the toolchain before going offline, since toolchain managers can otherwise try to fetch it.

```sh
python3 -B verify.py                 # clean Lean build, axiom audit, tests and controls
python3 -B twins.py                  # graph witnesses and independent lower checks
python3 -B quote.py 25 3             # 25 total jobs, 3 code bits, 36 of 188 types
python3 -B quote.py 25 3 --spares 7  # 20 of 188 with a generation-aware issuer
python3 -B migration.py examples/inventory.json
```

Run `python3 -B exhaust_nine.py` for the separate exhaustive construction check. It covers all 3,072 original nine-job tables and 43,008 upgrade plans. The lower bounds come from the proofs.

`python3 -B verify.py --python-only` is a partial check. `lake build` checks the proof library. [Reproduction instructions](docs/REPRODUCE.md) include the exact commands to check a quote or a different inventory.

| Question | Entry point |
| --- | --- |
| How few old types must we change? | [General formula and constructor](curve.py) |
| Can a third party check that price for a bit budget? | [Lean statement generator](quote.py) |
| Which protected records may we keep, and at what cost? | [Nine-job planner](migration.py) and [checked instance](proof/Example.lean) |
| What if minimizing disruption and minimizing money disagree? | [Two pricing regimes](docs/THEORY.md#weighted-prices) and [counterexample](outer.py) |
| Which future event makes two identical handoffs disagree? | [Finite compiler](handoff.py) and [witness](examples/unsafe.json) |

This work does not establish better LLM memory, real savings, production safety, or an advantage over explicit versioning. [Design freeze](PROTOCOL.md) and [scope changes](docs/RESULTS.md#experiment-history) distinguish the original questions from later proofs.

**Research lead** · Kamden Higgs, Higgs AI. Kamden set the question and directed the investigation. Codex developed the software, proofs and manuscript. Claude Code, Gemini and ChatGPT (Solara) helped challenge the design and interpretation. No independent peer review has taken place.

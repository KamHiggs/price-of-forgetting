# The Price of Forgetting

**How many old receipt types must change when two agents must support more job pairs within a fixed code budget?**

Suppose an old receipt says *job 6, code 2*. A new decoder agrees with the old one that a release is ready. Then two supporting reports are withdrawn. The old system can still point to a reserve check. The new one says to stop and inspect. The message never changed. Its meaning did.

This repository gives an exact answer for one family of binary handoffs. It includes a Lean 4 proof, an offline planner, independent small searches and a five-page [research note](docs/research-note.pdf). **Research draft.** Priority, external review and field performance remain open.

[![Offline experiment after both reports are withdrawn. The correct record says Ready while the new decoder says Hold.](docs/receipt.png)](lab.html)

**Try it.** Download [lab.html](lab.html) and open it in a browser. Withdraw both reports, reissue the receipt, then protect job 6 in the planner. All examples are fictional. The file works offline without an account, an API or a model.

## One exact result

Two central jobs can each be paired with any other job. The two can also be paired with each other. The original decoder has four codes. We upgrade it to handle **every pair**, keep the same job IDs, and give the receiver no indication of when a receipt was issued.

With nine jobs, 15 original pairs and four status assignments per pair, there are 60 old receipt types. The following minima allow the new decoder to change any entries, including those of the central jobs.

| Available codes after upgrade | Bits per code | Minimum types to replace | Types that can stay |
| ---: | ---: | ---: | ---: |
| 9 | 4 | 0 | 60 |
| 8 | 3 | 2 | 58 |
| 7 | 3 | 8 | 52 |
| 6 | 3 | 12 | 48 |
| 5 | 3 | Impossible | — |

A **type** is an original pair and its two binary status values. It may have thousands of copies. Every affected copy must be reliably replaced or excluded. If a copy can survive, keep the old meanings or carry a trustworthy version. The simulator does not retire anything.

**Try the cheap escape first.** In this example, a desk that knows the generation can issue a spare ID for new records of job 8. The address still fits in four bits, the code fits in three, and all 60 original types survive. We tested that alternative. It relaxes the stable-ID constraint. [See the controls.](docs/RESULTS.md)

There is a general [spare-ID theorem](proof/Alias.lean) too. At 25 jobs, adding seven IDs reduces the minimum from 36 to 20 of 188 types. The address still fits in five bits. Try both sliders in section 05 of the lab.

## The general theorem

Let $k$ be the number of jobs other than the two central ones. For an even final codebook size $N=4+2m$ with $m\geq 1$, put $B=\binom{2m}{m}$ and $D=\binom{2m}{m-1}$. An upgrade is possible exactly when $k+2\leq\binom{N-1}{N/2-1}$. When possible, the minimum number of old types that must change is

$$P(k,m)=\max\{0,\;2(k-B),\;4(k-B-2D)\}.$$

Every full fixed-width binary field gives an even number of codes for positive bit widths. [The Lean theorem](proof/Width.lean) includes the small budgets too. For three bits, the marginal price rises from zero to two types, then to four. At 36 total jobs the upgrade becomes impossible.

If the issuer can assign one extra address to each of $p$ designated noncentral jobs on new receipts, the minimum falls to $P(k-p,m)$. The capacity test still counts every job. For $0\le p\le k-1$, even [remapping every job](proof/Routing.lean) into the same $k+2+p$ addresses cannot beat this plan. The new address must depend only on the selected job. The issuing desk must reliably distinguish new records. Old receipts keep their literal addresses.

The classical capacity is known. Our candidate contribution is the **exact cost of changing the meanings of existing edge-row pairs** as a four-row binary book graph grows to a complete graph. [Mathematics](docs/THEORY.md) · [Prior work and scope](docs/RELATED.md) · [Evidence](docs/RESULTS.md)

## Run it

Python 3.9+ requires only its standard library for the planner and tests. Full verification also requires a locally installed Lean 4.24.0 matching [lean-toolchain](lean-toolchain). There is no Mathlib dependency. Preinstall the toolchain before going offline, since toolchain managers can otherwise try to fetch it.

```sh
python3 -B verify.py                 # clean Lean build, axiom audit, tests and controls
python3 -B quote.py 25 3             # 25 total jobs, 3 code bits, 36 of 188 types
python3 -B quote.py 25 3 --spares 7  # 20 of 188 with a generation-aware issuer
python3 -B migration.py examples/inventory.json
```

`python3 -B verify.py --python-only` is a partial check. `lake build` checks the proof library. [Reproduction instructions](docs/REPRODUCE.md) include the exact commands to check a quote or a different inventory.

| Question | Entry point |
| --- | --- |
| What is the lowest number of old types we can retire? | [General formula and constructor](curve.py) |
| Can a third party check that price for a bit budget? | [Lean statement generator](quote.py) |
| Which protected records may we keep, and at what cost? | [Nine-job planner](migration.py) and [checked instance](proof/Example.lean) |
| What if minimizing disruption and minimizing money disagree? | [Two pricing regimes](docs/THEORY.md#weighted-prices) and [counterexample](outer.py) |
| Which future event makes two identical handoffs disagree? | [Finite compiler](handoff.py) and [witness](examples/unsafe.json) |

This work does not establish better LLM memory, real savings, production safety, or an advantage over explicit versioning. [Design freeze](PROTOCOL.md) and [scope changes](docs/RESULTS.md#experiment-history) distinguish the original questions from later proofs.

**Research direction** · Kamden Higgs, Higgs AI. Codex developed the code, formalization and manuscript with AI design critiques from Claude Code, Gemini and Solara (ChatGPT). These consultations were not independent peer review.

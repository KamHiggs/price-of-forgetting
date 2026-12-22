# Proof map for the graph extension

[Read the argument](GRAPH.md) · [Inspect Lean statements](GRAPH_AUDIT.txt) · [Run the audit](REPRODUCE.md) · [v0.1 proof map](THEORY.md)

## What needs to be believed?

The claim concerns mathematical tables with a specified upgrade contract. Check the contract first. A successful Lean run establishes the formal implications using the pinned toolchain and listed dependencies. It cannot say whether an actual device uses those assumptions, whether the example is typical, or who first proved a similar result.

```mermaid
flowchart TD
    A[Four old rows and two anchors] --> B[Ordinary columns coincide up to complement]
    B --> C[Incomparable tails and symmetric chains]
    C --> D[Deletion lower bound]
    D --> E[Small deletion optimum]
    C --> F[Two prefix counts per clique]
    F --> G[Ordinary cell packing bound]
    A --> H[Balanced palette and orientation]
    H --> I[Coloring upper bound]
    I --> J[Matching certificates]
    G --> J
    J --> K[Aligned rows and colors]
    K --> L[Complete multipartite targets]
    K --> M[Regular graph pair]
    M --> N[Uniform copies at 6, 8 and 10 codes]
```

This is a mathematical dependency sketch. The Lean imports determine the actual build.

## Walk the proof backward

Start at [Copies.three_bits](../proof/Copies.lean) and expand [Palette.Exact](../proof/Palette.lean). The parameter k in `Exact` is the cell count. The type count is twice k. `last` is the largest ID, so the total job count is `last + 1`. `m` counts pairs of additional rows. For the 20-job graphs, take n = 1, last = 21, m = 2. All printed types are in [GRAPH_AUDIT.txt](GRAPH_AUDIT.txt).

| Question | Statement to inspect | Why it matters |
|---|---|---|
| What does a valid upgrade serve? | [Defense.Meets, grow](../proof/Defense.lean) | Compare unordered pairs once, with the smaller ID first. Every old anchor edge stays required. |
| What gets charged? | [Family.totalFee](../proof/Optimum.lean), [Readings.cells](../proof/Readings.lean) | A pair whose two answers change simultaneously still incurs one affected type. |
| Is there an input? | [Review.starts_exist](../proof/Review.lean), [Pairs.shared_start](../proof/Pairs.lean) | The old book exists at each size. Both prices quantify over all valid old books. |
| Can all old readings survive? | [Defense.shape_four, preserve_iff](../proof/Defense.lean) | A coloring test works under the stated prefix condition, even for an odd suffix length. |
| Can a small price be exact? | [Deletion.lower, exact_small](../proof/Deletion.lean), [Defense.budget_iff](../proof/Defense.lean) | The minimum B-color deletion number suffices within the one-edit capacity. |
| Can moved anchors beat the count? | [Packing.bill_bounds, clique, packing](../proof/Packing.lean) | Restrict to ordinary cells. The artificial fixed anchors serve only in a counting argument. |
| Is there one consistent decoder? | [Palette.firstRows, palette, coloring](../proof/Palette.lean) | Orders zero, one and two-edit columns together before allowing reuse. |
| Where is equality proved? | [Palette.sandwich](../proof/Palette.lean), [Layers.marginal, aligned](../proof/Layers.lean) | Equal lower and upper certificates imply a common minimizer. |
| Does this scale beyond two examples? | [Parts.sortedRows, multipartite](../proof/Parts.lean) | Any nonincreasing part populations within palette capacity supply the required rows. |
| Which two graphs? | [Regular.left, right, metrics, regular_pair](../proof/Regular.lean) | Two full adjacency matrices, symmetric and loop-free, with checked degrees, sorted local triangle counts and six-code optima. |
| Do the copies preserve prices? | [Copies.rows, cost, across, family, three_bits, ten_codes](../proof/Copies.lean) | For each positive n, expanding the graphs and reusing their colorings gives the stated optima. |
| Where can packing fail? | [Deletion.five_cycle, no_triangle](../proof/Deletion.lean) | The five-cycle costs one reading at six codes. Cliques of at most two cannot give a positive packing bound there. |

## Evidence levels

* **Kernel-checked.** The Lean theorems above. `Regular.metrics` uses twice the triangle count at each vertex, counting ordered neighbor pairs. `Copies.expand` reads the same masks using IDs modulo the 20 ordinary jobs. The cost formula for complete multipartite targets appears as the sum of per-job tolls.
* **Hand derivations.** The two population tails equal that sum. The clique, color, independence and deletion counts follow from the displayed rows and groups. The graph statistics for replicas follow by counting copies. See [the note](GRAPH.md).
* **Executable checks.** Independent Python code reads the same two masks, builds literal binary tables for a fixed old book and checks a lower bound by enumerating compatible columns. The six- and seven-job sweeps use fixed starting tables. Their output never enters a Lean proof.
* **Open.** Characterize optimal costs for unaligned graphs outside the small-deletion regime. Determine whether a cheaper non-palette table can beat the best cost coloring there. Establish priority or practical impact separately.

## Try to break it

1. Reuse a pattern on one required pair or flip a whole column to a more expensive orientation. [The tests](../tests/test_graphs.py) reject both mistakes, even though the latter still covers every pair.
2. Change one edge within a claimed clique. The certificate can lose its lower bound. A failed certificate leaves the true price unresolved.
3. Test a different original interface. [The boundary examples](DEFENSE.md) show how a single absent anchor edge or spoke changes the argument.
4. Check the natural-language interpretation against `#print` output. The [review file](../proof/GraphReview.lean) prints the definitions and selected axiom reports. [verify.py](../verify.py) compares the output byte for byte and audits dependencies for the full public theorem list. There is no independent second formalization or external kernel comparison.

## How the review was organized

Kamden Higgs set the research direction and requested the assumptions and failure cases. Codex developed the formalization, examples and analysis. AI reviewers working through the Higgs AI Crucible challenged overlapping costs, small tests and a mistaken inference about the number of free patterns at eight codes. Solara suggested the initial 20-job multipartite pair. The regular variants came from searching for compatible edge removals. We retained the exact graphs and witnesses, without treating the search as an unbiased sample. The first design freeze in [PROTOCOL.md](../PROTOCOL.md) covers the original investigation. This extension is exploratory.

For presentation we studied [PFR's formalization record](https://github.com/teorth/pfr/blob/master/formalization.yaml), the [Carleson blueprint](https://florisvandoorn.com/carleson/blueprint/), the [Equational Theories project](https://github.com/teorth/equational_theories), [Lean Liquid](https://github.com/leanprover-community/lean-liquid) and the ongoing [FLT project](https://github.com/ImperialCollegeLondon/FLT). We borrowed the practice of making scope, dependencies, checked statements and open questions easy to find. No affiliation, endorsement or independent peer review is implied.

# Related work and the claim to challenge

**Original question, v0.1.** Given a four-row binary covering array on a book graph, how many old edge-row projections must be invalidated to reach a complete graph with a prescribed number of final rows? We give matching bounds for every even row count and for all binary fixed-width budgets. An older result phrased as an extremal distance or a partial qualitative-independence problem could subsume it.

## Established ideas we use

| Topic | Prior work | Connection |
| --- | --- | --- |
| Covering arrays on graphs | [Karen Meagher and Brett Stevens, 2005](https://doi.org/10.1016/j.jctb.2005.03.005) · [Meagher's thesis](https://arxiv.org/abs/math/0701553) | Required pairs form graph edges. Our array convention transposes theirs. The upgrade target is a complete graph. |
| Binary strength-two capacity | [Lawrence et al., A Survey of Binary Covering Arrays](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=51256) | The classical results associated with Rényi, Katona and Kleitman–Spencer explain the fresh bound. The balanced-column construction is standard. |
| Antichains and symmetric chains | [Srinivasan, symmetric chains and the BTK construction](https://arxiv.org/abs/1001.0280) | We use a self-contained Boolean chain decomposition and a width argument for a product with a three-element chain. The chain method is established. |
| Evolving a test plan | [IBM Research and Tel Aviv University, FSE 2018](https://research.ibm.com/publications/modify-enhance-select-co-evolution-of-combinatorial-models-and-test-plans) · [Research project](https://smlab.cs.tau.ac.il/ctd/) | Test changes, reuse and suite size are already studied together on industrial models. A priority review should check whether any fine-grained reuse objective implies the edge-row price here. |
| Reusing combinatorial tests | [Bombarda and Gargantini, incremental generation from existing seed tests](https://cs.unibg.it/gargantini/research/papers/IWCT2023_pMplus.pdf) · [On the Completion of Partial Combinatorial Test Suites, 2025](https://link.springer.com/article/10.1007/s42979-025-03937-y) | Reuse and completion are established engineering objectives. Here an original row number remains meaningful to receivers. Charge each changed original pair projection once, irrespective of how much coverage the final suite achieves. |
| Functional compression | [Feizi and Médard, On Network Functional Compression](https://arxiv.org/abs/1011.5496) | Distributed senders can communicate what a receiver needs to compute. Our finite simultaneous-message example uses exact correctness on feasible inputs, with all future answers as the function value. No asymptotic rate claim. |

The problem differs from charging one unit per changed row, one per changed bit, or one per missing final assignment. For example, changing two bits of the same pair in the same old row damages just one reading on that pair. A changed anchor can affect many old edges, and coverage can remain perfect while a prior reading becomes invalid.

## Priority is unresolved

A targeted search on 22 December 2026 UTC covered covering arrays on graphs, extending and repairing arrays, incremental combinatorial test generation, partial test suites, minimum changes and Hamming distance, symmetric chains and functional compression. It located the adjacent methods above. It did not establish whether the cost curve appeared earlier under another name. This was not a systematic literature review.

Before claiming priority, seek an independent combinatorics review, specifically on partial covering array completion with a fixed submatrix, minimum-edit design extension, extremal intersecting families with constrained initial coordinates, qualitative independence and recourse in evolving test suites. A prior result matching only fresh capacity, the product width or the receipt story would not by itself settle whether the exact recourse formula is known.

## Good ways to disprove the interpretation

1. Check whether the target system already sends a generation signal in its ID, framing, packet length or a reliable timestamp. If so, benchmark a versioned decoder first.
2. Check whether each source knows which endpoint the receiver will ask about. If known, sending that single bit can suffice.
3. Verify that either endpoint may be selected and that all four joint assignments are feasible. Otherwise the covering condition can be too strong.
4. Price actual old copies, dependencies, access and recall coordination. Counting types alone may select a poor operational policy.
5. Separate the cost of a code field from the storage, update, authentication and distribution of the table. The present proof measures one fixed field and the number of legacy types affected.
6. Determine whether a wrong answer can safely become an explicit request for clarification. Interactive or abstaining receivers obey a different contract.

A useful next research problem is the unrestricted weighted frontier outside the first band. Another is a matching formula for arbitrary odd row counts.

## Graph extension

Three established lines of work matter for v0.2.

1. **Underlying graph problem.** [Meagher's thesis](https://arxiv.org/abs/math/0701553) studies covering arrays on graphs and qualitative independence. A column is a vertex of a host graph. Compatible columns are adjacent. Here each host assignment also incurs a charge for changing an old four-bit prefix.
2. **Cost coloring and bounds.** [On the cost-chromatic number of graphs](https://www.sciencedirect.com/science/article/pii/S0012365X96000052) studies costs associated with colors. [Wu and Hao](https://arxiv.org/abs/1303.6761) use clique decompositions for lower bounds in minimum sum coloring. The broader idea of certifying an optimum by matching a coloring to a partition has precedents, including [Greene–Kleitman saturation and its limits](https://arxiv.org/abs/math/9807175). The two tier changes here come from the four-row decoder geometry. The proof must lower-bound even those tables that use arbitrary, unbalanced columns or change anchors. A bound on the best coloring alone could leave such tables unpriced.
3. **General finite formulation.** Compare [minimum-cost homomorphisms](https://arxiv.org/abs/1602.07827). For fixed final N, enumerate the two new anchor columns subject to covering all four outcomes together. For each choice, keep all length-N binary columns that cover both anchors, and join two when they cover each other. An assignment of ordinary jobs into this host that preserves the edges of H is precisely a feasible continuation for those anchors. Charge each assigned column its old-cell disagreements for that job, or the affected old types on its two anchor edges. Add the fixed anchor cells or the anchor-pair fee once. Minimizing over anchor choices is an exact finite formulation for either objective. Joint budgets retain both charges. This reduction by inspection is a useful reference for small cases, with no efficient general optimizer claimed.

**What to look for in prior work.** An earlier calculation of the same migration price under old numeric codes, or a theorem that implies it directly, would narrow the contribution. The candidate results are the decoder-specific cost bounds, their simultaneous attainment on the stated target families and the explicit matched counterexamples. The coloring, clique and array techniques have independent histories. The literature check was targeted, with no systematic priority finding.

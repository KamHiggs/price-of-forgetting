# Defending The Price of Forgetting

[Graph result](GRAPH.md) · [Lean proof map](BLUEPRINT.md) · [Reproduce](REPRODUCE.md)

## Start with the decision

Two releases pass the same check today. Withdraw the primary report and the backup. One decoder says a reserve exists, the other says it doesn't. A test of today's answer missed the difference. The research question is how many old meanings must change even with the best possible redesign under a fixed interface.

Ask the reviewer to change one requirement. Seven ordinary jobs plus two central jobs, eight final codes. Requiring every pairing costs two old report types. Exempt just one pair of ordinary jobs and the cost is zero. The same number of jobs and codes can cost different amounts. That single edge explains why workload matters.

## Why the curve bends twice

Read a column vertically. It tells you how one job answers at each numeric code. Originally two central jobs A and B can be paired with each other or any ordinary job. Each ordinary job has two incident old pairs. The sender must choose one row that will work for either job and every pair must allow all four binary outcomes. Only four old rows exist, so every outcome occurs exactly once per required pair.

Sort the rows by A and B. We can swap yes and no separately in any column of both tables for analysis, then undo it. The two central columns and any ordinary column then look like this.

| Original code | A | B | Ordinary job |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 1 | 0 | 1 | 1 |
| 2 | 1 | 0 | 1 |
| 3 | 1 | 1 | 0 |

If the ordinary column starts at 0, the second row must be 1 to supply both answers with A at 0. The third must be 1 for B at 0. That forces 0 on the last row. Every ordinary job starts with the same four-bit column after these swaps. This is the constraint the new codes must overcome.

Let k count ordinary jobs and let 2m extra rows be available, with m positive. Set B = C(2m,m) and D = C(2m,m−1). Here C is the binomial coefficient, and B now denotes a count.

**First limit.** Two ordinary jobs whose old bits stay intact have only the new rows to distinguish them. Each must sometimes say yes while the other says no. Think of each suffix as a set of yes positions. Neither set may contain the other. Such a family is an antichain. A symmetric chain partition of the binary cube gives at most B sets. All weight-m suffixes attain this bound. Changing one ordinary bit damages its two old pair reports, even if an anchor changes at that row too. Distinct ordinary cells charge disjoint pair-row types. Thus the fee is at least 2(k−B).

**Second limit.** We cannot assume a competitor will keep all B perfect columns. They might sacrifice one to buy cheaper edits elsewhere. Count unchanged leaves twice and single-edit leaves once. Split the four old positions into two groups, each containing one old 0 and one old 1. In each group consider untouched columns and those edited once in that group. Three prefixes are possible. For one group these are 0010, 0110, 1110, nested in that order by inclusion of their yes positions.

The suffix cube has B symmetric chains. Exactly D visit the layer below the middle. The other B−D have a single element. A singleton allows at most one column because the prefixes are nested. Each longer chain allows at most three, one per prefix. So each group contains at most (B−D)+3D = B+2D columns.

If u jobs are untouched and s have exactly one edit, then 2u+s ≤ 2B+4D. At least s+2(k−u−s) = 2k−2u−s ordinary cells must change. Doubling gives 4(k−B−2D). Both bounds apply even to redesigns that edit the central jobs.

**Why the maximum is exact.** Costs are nonnegative and both inequalities apply to every plan. To attain their maximum, keep up to B columns intact. For each of the four old positions one flip permits D distinct suffixes that restore equal overall weight. This gives 4D additional jobs at two report types each. For any remaining jobs choose unused balanced columns up to complement. Of the two orientations at least one differs from the old prefix in at most two positions. It costs at most four report types. Balanced columns that are distinct and noncomplementary supply all four outcomes. No balance restriction was imposed on competing plans.

| Region | Minimum affected types |
| --- | --- |
| k ≤ B | 0 |
| B < k ≤ B+4D | 2(k−B) |
| k > B+4D within capacity | 4(k−B−2D) |

The lines cross at B+4D. The 2D inside the last formula is an intercept term. There are 4D one-flip slots. Total jobs must fit within C(3+2m,m+1). At eight codes B = 6, D = 4. There are six free ordinary slots, sixteen one-edit slots, and eleven two-edit slots before the two anchors plus thirty-three ordinary jobs exhaust capacity. With 25 total jobs the charge is 16×2 + 1×4 = 36. Seven additional IDs for new issues can reduce the charge to 20 under the separate routing theorem. That option requires reliable issuance.

## Which assumption does the work?

| Change | Step lost | What survives |
| --- | --- | --- |
| Omit one new ordinary pair | Related jobs need distinct patterns only along edges. A global antichain is no longer necessary. | The old complete-graph construction still works as an upper bound when it fits. |
| Remove the old edge between the anchors | The anchor columns may coincide. The old graph alone no longer forces a common ordinary prefix. | At five jobs and six final codes, the same old graph K₂,₃ has examples costing either 0 or 2 depending on the table. |
| Remove one old spoke | A changed ordinary bit may now affect just one old pair. | The identical old table admits an example whose price drops from 2 to 1. |
| Keep a reliable version field | The same ID and code can now be distinguished across generations. | Keeping old and new decoders can preserve every old reading. Storage and rollout still have costs. |
| Charge outstanding copies or business risk | The factor of two per changed ordinary bit no longer prices the objective. | The combinatorial count remains an inventory of affected types. |
| Use more than four original rows | The old four-row forcing argument no longer follows. | A separate structural condition suffices for the zero-edit test. |

## What generalizes

**No changes.** For an arbitrary original graph with four rows where every job occurs in a covered pair, every column has two yeses. Normalize the first bit of each column to zero by complementing as needed. Two distinct normalized columns already cover all four outcomes. Draw an edge only between jobs that now need to pair and whose normalized old columns are identical. Call this the conflict graph.

With r extra rows, preserving all old readings is possible exactly when this conflict graph can be colored with C(r,⌊r/2⌋) colors. A coloring assigns labels so neighbors have different labels. For necessity give each tail the index of its symmetric chain. Adjacent tails must be incomparable. For sufficiency give each color a distinct middle-weight tail. The old columns already supply both equal outcomes on each conflict edge. The tails add both unequal outcomes. This works for odd as well as even r.

The weaker hypothesis actually used by `Defense.preserve_iff` is pairwise. Each required pair, after normalization, either already covers all four outcomes or has identical nonconstant old columns. `Defense.shape_four` verifies this for four old rows without isolated jobs. This is a sufficient structural hypothesis. We make no claim that it is the weakest possible for arbitrary starting tables.

**Some changes.** Return to the old book with fixed IDs. Keep the original edges and request any graph H of additional pairs among the ordinary jobs. Let τ be the fewest ordinary jobs you could set aside to make the remainder B-colorable. Setting jobs aside is only a way to count, and the repaired table must still serve every job.

When τ ≤ 4D the exact minima are 2τ affected report types and τ changed old readings, reached together. Every repair leaves a B-colorable set of untouched ordinary jobs, so it must touch at least τ. Conversely the untouched jobs can share colors. Give the other τ jobs distinct one-edit slots. `Deletion.exact_small` proves this price. `Defense.budget_iff` states this as a decision problem for two simultaneous budgets. `Defense.suffice` even permits reusing the edit slots when the selected subgraph is 4D-colorable. Finding the smallest such set for a large arbitrary graph is an optimization problem in its own right.

**Boundary.** With six codes B = 2 and D = 1. Seven mutually adjacent ordinary jobs require setting aside five to leave a two-colorable pair. The tempting extrapolation 2×5 = 10 fails. The complete-graph theorem requires 12. `Defense.beyond` checks the latter result.

## Questions worth rehearsing

- **Why can't you just store the version?** If you can, start there. The theorem studies the cost of losing that distinction. An actual deployment must first establish the interface really is constrained.
- **Why can't you count jobs or even colors?** On six ordinary jobs compare two triangles that share one job plus an isolated ordinary job against two separate triangles. Each has six added edges and requires three colors. At six codes, editing the shared job breaks both odd cycles. The disjoint case needs two edited jobs. The fees are two and four.
- **What did Lean verify?** Conditional statements about mathematically specified tables. Humans still have to check that the interface, permitted upgrades and cost match a real system. The stress test is separate Python code.
- **What is established work?** Meagher and Stevens studied covering arrays on graphs and generalized coloring in [2005](https://doi.org/10.1016/j.jctb.2005.03.005). The defensible question here is what changes when old numeric meanings must be retained or charged for. Priority on these prices remains open.
- **What would make this relevant to CogniMaps?** Compare two real versions on frozen records, withdraw formerly decisive evidence, and compare decision, basis and obligation. Try explicit versioning first. Count actual copies separately. A compatibility test can use the idea even when the exact formula does not apply.

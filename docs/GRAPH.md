# How much does a new pairing cost?

**Kamden Higgs · Higgs AI · Research note 2 · v0.2.0**
[Definitions and proof map](BLUEPRINT.md) · [Lean output](GRAPH_AUDIT.txt) · [Raw witnesses](../results/twins.json) · [Complete-target foundation](THEORY.md)

**Result.** Two upgrade requests can agree on size, degree at every ordinary job, sorted local triangle counts, clique number, chromatic number and independence number, yet differ by a factor of two in the minimum number of old readings that must change with an eight-code budget. There are examples of unbounded size. We prove the prices in Lean for all valid starting tables of the stipulated form. The examples are constructed, with no production data.

## The contract

A job is an ID whose answer at any given numeric code is a bit. A sender names a required pair and has to be able to encode **any** of its four pairs of answers. One code must work whichever endpoint a receiver reads. A decoder is a table, one row per code and one column per job. Every required pair of columns must display 00, 01, 10 and 11 somewhere. This is a binary covering array on a graph.

Initially there are exactly four codes and two central jobs (anchors) 0 and 1. They pair with one another and with each of the other jobs. These are all the old edges. Keep those edges and add any graph $H$ of allowed pairings among the ordinary jobs. The receiver uses the same job IDs and code numbers with no generation tag. New rows cost nothing. Count two different harms on **old** rows.

* A **changed reading** is one old (job ID, code) cell with a new bit.
* An **affected type** is one old (required pair, code) whose pair of bits changes. Changing both endpoints still charges that type once.

Each old edge used every code exactly once for its four outcomes. The type count therefore has a direct meaning. No frequency, outstanding copy count, traffic model or monetary value enters either objective. In all the exact results here, a single table attains both minima, against competitors allowed to change both anchors.

## Check the surprise by hand

![Each horizontal group is a clique. Two seven-job groups force two changes on the left. One such group forces one on the right.](twins.svg)

This is a certificate diagram. Each horizontal group is a clique, meaning **every two jobs in the group must work together**. The thin lines group the IDs. The graph has many more edges than are drawn. Each vertical group is an independent set, so its jobs can share a decoder column. The two sides represent different pairing requests for the very same old decoder.

**Lower bound.** Sort the old rows by the anchor answers. Complement each ordinary column if needed in both tables. Every ordinary column starts as 0110, since each anchor paired with it has to produce all four combinations. At eight total codes there are four fresh bits at the end. For two untouched jobs to pair, each suffix must have a 1 where the other has a 0. Group the four-bit suffixes into these six inclusion chains (each step turns on a bit).

```text
0000  1000  1100  1110  1111
0100  0110  0111
0010  1010  1011
0001  1001  1101
0101
0011
```

At most one member of a chain can appear in a clique of untouched jobs. A seven-job clique forces a change. The two seven-job cliques on the left have no shared job, so two changes are unavoidable. On the right, one is unavoidable. A changed ordinary cell affects its two distinct old anchor edges, even if the anchors also change.

**Upper bound.** Use this decoder. Each vertical group in the figure gets one column. Entries run down a job's column in code order. Normalization can be undone for any valid starting table.

| Job or vertical group | Old bits | Eight-code column | Old changes per job |
|---|---|---|---:|
| Anchor 0 | 0011 | 00110011 | 0 |
| Anchor 1 | 0101 | 01010011 | 0 |
| 1 | 0110 | 01100011 | 0 |
| 2 | 0110 | 01100101 | 0 |
| 3 | 0110 | 01100110 | 0 |
| 4 | 0110 | 01101001 | 0 |
| 5 | 0110 | 01101010 | 0 |
| 6 | 0110 | 01101100 | 0 |
| 7 | 0110 | 11100001 | 1 |

These balanced columns are distinct and no two are complements. Thus every cross-group pair works. Only the last group changes, entirely at code 0 for this concrete old table. That is jobs 20 and 21 on the left and job 21 on the right. The lower bounds are attained. There are 88 old readings and 164 old types on each side.

## What matches and where it stops matching

Begin with all cross-group edges. Group sizes are (4,4,4,2,2,2,2) versus (4,4,3,3,3,2,1). Both graphs have 168 edges. In each, remove 28 edges while preserving all horizontal cliques to make both 14-regular and match the sorted local triangle counts. Exact [adjacency masks](../proof/Regular.lean) and [edge lists](../results/twins.json) specify the result. Bit j of mask i refers to jobs i+2 and j+2. All graph statistics below exclude the anchors.

| Ordinary graph statistic | A | B | How to check |
|---|---:|---:|---|
| Jobs / edges | 20 / 140 | 20 / 140 | Every job has degree 14 |
| Triangles | 424 | 424 | Per-job counts have the same multiset, 61×1, 62×3, 63×8, 64×1, 65×5, 66×2. Sum and divide by three |
| Largest clique / fewest colors | 7 / 7 | 7 / 7 | First horizontal row and the seven vertical groups |
| Maximum independent set | 4 | 4 | At most one per horizontal row. The first group attains four |
| Fewest vertices to delete to be bipartite | 12 | 12 | At most two per horizontal row can stay. The first two groups attain eight |
| Fewest vertices to delete to be six-colorable | **2** | **1** | At most six per row. Remove the seventh group |

The last row is the distinction the eight-code budget detects. Other statistics could distinguish these graphs too. The two graphs were selected for the stated matches. They do not estimate the prevalence of this pattern.

| Final usable codes | A, cells / types | B, cells / types | Reason |
|---|---:|---:|---|
| 6 | 14 / 28 | 13 / 26 | Only two free patterns and four one-edit patterns |
| **8** | **2 / 4** | **1 / 2** | Six free patterns |
| 10 | 0 / 0 | 0 / 0 | At least seven free patterns |

Six is a restricted codebook. Eight allows all three-bit codes. Ten is a further increase in usable codes and requires a larger field. At six codes both graphs have the same two-color deletion number, yet it underprices each of them.

**Scaling.** Replace each vertex by n mutually nonadjacent copies. Replace every original edge by all n² edges between its two copy sets. Each vertical group is still independent. Use n parallel copies of each horizontal clique. The costs above multiply by n for every positive integer n, with the same two anchors. [Copies.family, three_bits and ten_codes](../proof/Copies.lean) prove the three costs. At eight codes the absolute gap is n readings, or 2n types. The ratio remains two. Relative to all old readings the gap is $n/(80n+8)$. A large ratio of repair counts can coexist with a small share of old readings.

The graph statistics scale by direct counting. There are 20n ordinary jobs, degree 14n, 140n² edges and 424n³ triangles. Each copy belongs to n² times the old local triangle count. The clique and color numbers remain seven. The same horizontal bounds and vertical witnesses give maximum independent size 4n, bipartite deletion 12n and six-color deletion 2n versus n. These scaling arguments for the statistics are hand proofs. Lean checks the base degree and local triangle profiles and the entire scaled **price** family.

## General theorem

Write $N=4+2m$ for $m\ge1$, $B=\binom{2m}{m}$, $D=\binom{2m}{m-1}$ and $A=\binom{3+2m}{m+1}$. Use a proper coloring with q colors numbered from 0 and $q+2\le A$. Reusing a color is allowed only between nonadjacent ordinary jobs. The capacity test in this construction counts colors plus anchors. A repeated column can serve many jobs.

Give color $j$ an edit allowance

$$
c_j=\mathbf{1}_{j\ge B}+\mathbf{1}_{j\ge B+4D}.
$$

Each ordinary job pays its own allowance. For any coloring f we can attain **at most** $\sum_v c_{f(v)}$ changed cells, and at most double that many affected types. The [palette construction](../proof/Palette.lean) orders the columns of an auxiliary complete target by cost, then assigns a copy to each job of the corresponding color, undoing the original bit complements.

For a lower bound, put ordinary jobs into cliques. A clique of size s needs at least

$$
L(s)=\sum_{j=0}^{s-1}c_j=\max\{0,s-B,2s-2B-4D\}
$$

changes **on those ordinary jobs alone**. The [two counting arguments](DEFENSE.md) apply inside each clique. Adding whole report totals separately could count the same anchor damage repeatedly. Count only ordinary cells, then charge their two incident old types. When every ordinary job occurs at most r times in a collection of cliques, the sum of their L values is at most r times the cell cost and twice that sum is at most r times the type cost. This also permits rational weights after clearing denominators. [Packing.packing](../proof/Packing.lean) proves both inequalities.

**Agreement proves optimality.** Partition the jobs into cliques. If every clique of size s uses precisely colors 0 through s−1, its lower sum equals its upper sum. This proves both minima. These are checkable local conditions in [Layers.aligned](../proof/Layers.lean). They impose no requirements on edges between different rows except proper coloring.

**Complete multipartite corollary.** Split jobs into q groups with nonincreasing sizes $w_0,\ldots,w_{q-1}$. Require every cross-group pair and no within-group pairs. Use the group number as color. Form each horizontal clique from the jobs of the same rank within their groups. The nonincreasing sizes mean each row uses an initial segment of colors. If $W(t)=\sum_{j\ge t} w_j$, the exact cell price is

$$
W(B)+W(B+4D).
$$

The type price is twice this value. [Parts.multipartite](../proof/Parts.lean) states the equivalent sum over vertices and constructs the rows from the ordering. Removing cross-group edges preserves this price whenever the horizontal clique certificate survives.

## What could refute a broader claim?

* A five-cycle has no clique larger than two. At six codes even the fractional clique lower bound is zero. It takes one deletion to make the cycle bipartite, and the true price is **one cell, two types**. [Deletion.five_cycle and no_triangle](../proof/Deletion.lean) check the cost and obstruction. Tightness requires proof.
* Reserving fewer codes, changing the old graph, charging repeated copies or allowing a version tag changes the problem. [Which assumption does the work?](DEFENSE.md#which-assumption-does-the-work)
* A codebook can use columns outside the displayed palette. We have no general proof that minimum-cost coloring always gives equality for arbitrary targets. [Related work and a larger exact search space](RELATED.md#graph-extension)

[Reproduce the checks](REPRODUCE.md) · [Return to the main page](../README.md)

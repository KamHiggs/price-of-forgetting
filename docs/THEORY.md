# Mathematical specification and proof map

[Return to the repository](../README.md) · [Short paper](research-note.pdf) · [Reproduction](REPRODUCE.md)

## Model

Number $k+2$ jobs from $0$ to $k+1$, with $k\geq1$. The original graph consists of triangles sharing one edge, the book $K_2 \vee \overline K_k$. Jobs 0 and 1 are adjacent anchors. All other jobs are leaves joined to both anchors. There are $2k+1$ edges and $4(2k+1)$ old types.

A report is $(a,b,x,y)$ where $a<b$ is an edge and $x,y$ are arbitrary bits. A desk knowing the report sends one code. The other desk communicates a fixed job ID, either $a$ or $b$. The code desk cannot see the choice. The receiver gets the ID, code, shared decoder and public events. No other field, timing, framing or version conveys information. There is no abstention, interaction or probabilistic error. A spare address or an era bit changes the problem.

A table $T$ has one row per code and one column per job. The decoder reads $T_{r,i}$ for code $r$ and ID $i$. The report is encodable exactly when some row projects to $(x,y)$ in columns $(a,b)$. Both selections must work, so each edge must realize $00,01,10,11$. This is a binary covering array on a graph, transposed relative to some literature.

In the handoff interpretation the primary report is used first, then the backup, then the selected reserve. A missing reserve yields hold and inspect. Stale and unrelated events leave the decision unchanged. With both public reports gone, different reserve bits necessarily give different outputs. With fewer than two withdrawals, equal current outputs can conceal those differences. [Meaning.lean](../proof/Meaning.lean) proves the full decision, basis and duty equivalence for this rule. The information-theoretic statement applies to any decoder required to distinguish the two reserve outcomes, since its decision after both withdrawals supplies a bit at each row and ID.

## What changes cost

The old decoder $T$ has four rows. Every covered edge uses all four rows bijectively for its four assignments. In a proposed $N$-row decoder $U$ for the complete graph, charge an old edge-row pair once if either value changes.

$$
L(T,U)=\sum_{\{a,b\}\in E_{\rm old}}\sum_{s=0}^3
[(T_{s,a},T_{s,b})\ne(U_{s,a},U_{s,b})].
$$

The same two-bit reading reappearing at a *different* row still requires replacing the old type. One type can stand for many real copies. The price measures distinct types, with no claim about the number of users, bytes, dollars or actual replacements. Numeric code values are stable, zero-extended into the common width. This definition accounts for an agent failing on just one endpoint, even if the other endpoint still works.

## Exact price

For $N=4+2m$ with $m\geq1$, put $B=\binom{2m}m$, $D=\binom{2m}{m-1}$ and $A=\binom{N-1}{N/2-1}$. For **every** valid original table an upgrade with a budget of $z$ types exists if and only if

$$
k+2\le A\qquad\text{and}\qquad
\max(0,\,2(k-B),\,4(k-B-2D))\le z.
$$

The formula depends only on size. Which types change does depend on the old table. The assertion quantifies over arbitrary complete replacement tables, including changes to anchors and multiple old bits per leaf.

### Lower bounds

1. Complement corresponding columns of both tables where needed so the first old row is zero. This bijection preserves price and feasibility. The anchors realize each pair of bits once. A leaf must meet both anchors in all four assignments. Its old prefix is the XOR of the normalized anchors. Thus all leaves share a two-one prefix $p$.
2. For leaves keeping that prefix, both directions of disagreement must occur in the $2m$ suffix positions. The suffix supports form an antichain of size at most $B$. Each changed old leaf cell incurs a charge on two distinct incident old edge-row pairs, irrespective of anchor edits. Hence $L\ge2(k-B)$.
3. Partition the four old positions by anchor 0's old bit. Each group contains one zero and one one of $p$. For each group count the leaves whose prefix is unchanged or differs in just one position of that group. The three permitted prefixes form a chain under inclusion. For example $0010 < 0110 < 1110$. A comparable pair of full supports would miss a direction of disagreement. Thus these leaves form an antichain in a three-element chain times the Boolean cube on $2m$ coordinates.
4. Partition that cube into symmetric chains. There are $B$ chains, exactly $D$ of which extend below the middle rank. A singleton crossed with a three-element chain accommodates at most one antichain point. A longer chain allows at most three, one per prefix. Each group therefore gets at most $B+2D$ counts. An unedited leaf gets two counts, a single edit gets one and multiple edits get zero. At least $2k-2(B+2D)$ old leaf cells change. Doubling gives the second price bound.
5. For capacity, independently normalize the new table's first row to zero. The remaining $N-1$ coordinates must distinguish both directions on every pair, giving an antichain of size at most $A$. This is the standard even-row binary capacity bound.

### Construction

Two distinct noncomplementary columns of weight $N/2$ cover all four assignments. Equal weight makes both directions of disagreement necessary. No shared one would make them complements, and the same holds for shared zeros.

- Give the anchors balanced suffixes. Retain up to $B$ leaves with distinct suffixes of weight $m$.
- For each of the four possible edit positions take up to $D$ additional leaves. Raise a zero and use a suffix of weight $m-1$, or lower a one and use the complement of such a suffix. Use different tags *within* each position. Reuse across positions is safe because the prefixes distinguish the columns. Two leaves agree at some untouched old coordinate. Each leaf originally agreed twice and differed twice with either anchor, so a single flip retains agreement and disagreement.
- Once those slots fill, choose further balanced columns from unused complement classes. Exactly one orientation of each class contains the last position, giving $A$ classes. Choose an orientation differing from the original four-bit prefix in at most two places. Each such leaf costs at most four types. Undo normalization.

The construction attains the lower bound. No assumption about equal column weight was needed for the lower bound. For $b$ code bits we can allocate $N=2^b$ rows, padding unused values arbitrarily. For $b<2$ the anchor pair alone is impossible. At $b=2$, exactly one leaf fits. Hence the result covers **all fixed bit budgets**. It leaves prescribed odd codebook sizes outside the general formula. Nine jobs with seven or nine codes are treated separately.

## Trading addresses for recall

In the [additional experiment](ALIAS.md) the address desk can tell which receipts are newly issued. The original receiver continues to read literal IDs. Reserve one new address each for the last $p$ leaves, with $0\le p\le k-1$. Both anchors and the first $k-p$ leaves keep their IDs. The selection of leaves is immaterial for unit prices, by relabeling. It may matter for monetary cost.

The capacity condition is unchanged. The exact price is $P(k-p,m)$. For the lower bound, restrict the upgraded table to the jobs whose IDs never changed. These jobs already force that charge. For the upper bound, solve the smaller problem using balanced columns. Complete its columns to a full table by taking unused complement classes, one for each new address. Leave the old addresses of reassigned jobs untouched. The two anchor prefixes are unchanged, so all old readings involving reassigned jobs survive. The lower bound even allows edits to these parked addresses.

This uses $k+2+p$ physical IDs. For three code bits and 25 jobs the five-bit address field has seven spare IDs if none are reserved. Under this specific rule, seven spares save 16 old types. The eighth requires an additional address bit. A generation bit may offer a better alternative once more bits become available. This result assumes a trusted issuing desk and a fixed old lookup. It makes no optimality claim over more general routing schemes.

### What if every job can move?

The [last extension](ROUTING.md) lets the issuer choose **any** map from new logical jobs to $k+2+p$ addresses, with $0\le p\le k-1$. Old reads keep their literal addresses. New addresses depend only on the selected job. The resulting price is still $P(k-p,m)$.

1. Distinct jobs must map to distinct addresses. Otherwise their two unequal assignments could never be read from one table row. The new map therefore leaves exactly $p$ addresses unused. Call the addresses it uses active.
2. Every pair of active addresses is covered, irrespective of which jobs moved there. Among old leaf addresses, at most $p$ are inactive. The unedited count bound on the active ones is still $B$. The total unedited count is at most $B+p$.
3. Each of the two three-prefix chain bounds on active addresses is still $B+2D$. Allowing the inactive addresses raises each bound by at most $p$. The old charge calculation is on physical addresses and continues to hold, even for moved anchors. Substitution gives both lower bounds with $k$ replaced by $k-p$.
4. The designated spare-address construction attains the resulting lower bound. It also witnesses why the simpler design suffices. Only this construction needs to keep the two anchors fixed.

An issuer that sees the other endpoint, the status or the code when choosing an ID could convey extra information. This theorem deliberately excludes those channels.

## Two prices with a shared identity directory

Fix the same graph, four original rows, $N=4+2m$ with $m\ge 1$, and $0\le p\le k-1$. Feasibility still requires $k+2\le\binom{3+2m}{m+1}$. Let $C$ count old address and code pairs whose Boolean readings change. Let $F$ be the number of affected old pair-row types. The exact thresholds, attainable together, are

$$
F_{\min}=P(k-p,m),\qquad C_{\min}=P(k-p,m)/2.
$$

**Lower bound.** Allow any job-only remapping. For counting, temporarily put the old anchor cells back. This can only decrease $C$. The resulting auxiliary table need not cover the new graph. It still covers all pairs of active old leaf addresses, which suffices for the two capacity arguments above. At most $p$ old leaves are inactive. Consequently the auxiliary table's charge is at least $P(k-p,m)$. Each changed leaf cell in that table affects precisely its two incident reports, with no overlap. Its charge is therefore twice its cell count. This proves the cell bound even for plans that edit both anchors. In general one cannot divide the charge of an arbitrary plan by two.

**Attainment.** Leave both anchors fixed and give the last $p$ leaves fresh addresses for new issues. Keep the old readings for their original addresses. The attaining construction above has charge $P(k-p,m)$, so the two-per-cell identity applies. A directory returns the original job for every old ID and maps each alias to its job. [Readings.unrestricted](../proof/Readings.lean) permits arbitrary maps for bit coverage. [Readings.joint](../proof/Readings.lean) asks for the stronger directory as well. Both have the same feasibility and budget thresholds.

**Observable meaning.** For each new pair and each pair of status bits, `new_outputs` obtains one row that yields the intended decision, basis and inspection duty for either endpoint on every finite list of the specified events. This follows from coverage and the directory. For an old reading, `old_failure` uses [Meaning.change_iff](../proof/Meaning.lean) to show that its output changes exactly when its bit changes and both withdrawals have occurred. Two events already suffice to witness failure. Correct issuance is a separate assumption. See [the counterexample](RESULTS.md#one-cell-two-reports).

## Weighted prices

Let $d=k-B$ be nonnegative. Give each old type a nonnegative integer price or mark it protected. An edit of cell $(s,i)$ with $i\ge2$ touches the old types on $(0,i)$ and $(1,i)$ at row $s$. The input rates for that choice sum. Protecting either type excludes that choice.

- **$0\le d\le D$.** Every choice of one row on each of any $d$ distinct leaves is attainable. Every successful table changes at least $d$ leaves. Choose $d$ of those and one changed old cell per leaf. The construction yields a table affecting a subset of the original damaged types. Thus the inclusion-minimal recall sets are exactly those $\binom{k}{d}4^d$ choices. Per-leaf minimum followed by the $d$ cheapest leaves solves the unrestricted nonnegative pricing problem. If too few leaves are eligible the protections are infeasible at this budget. Sorting in [book.py](../book.py) takes $O(k\log k)$ plus output construction.
- **$0\le d\le4D$.** Achieving exactly $2d$ types forces one old cell on each of $d$ leaves and no anchor edits. An anchor edit alone damages the anchor-anchor pair. Unchanged leaves together with those changed only at position $s$ still need both directions of disagreement in the $2m+1$ coordinates retaining $s$ and the suffix. Their combined count is at most $B+D$. Exactly $B$ are unchanged, so each old position may be used at most $D$ times. The construction realizes every assignment satisfying those capacities.
- **Pricing only among minimum-type repairs** now reduces to a flow of $d$ units from leaves of capacity one to four positions of capacity $D$. [matching.py](../matching.py) returns a lower-bound witness. Let $c_{is}$ be eligible prices. For nonnegative penalties $\alpha_i,\beta_s$ and a level $h$ satisfying $c_{is}+\alpha_i+\beta_s\ge h$ on every eligible edge, any assignment costs at least $dh-\sum_i\alpha_i-D\sum_s\beta_s$. This follows by summing over chosen edges and using capacities. The checker demands equality with the returned price. Infeasibility from this particular solver refers only to minimum-type plans.
- **Why the restriction matters.** With five leaves and six rows, $B=2,D=1,d=3$. Make the first two old rows cost 1 per type and the others 100. Every six-type repair needs at least three different old positions. Its cheapest price is 204. The [eight-type construction](../outer.py) costs 8. The unrestricted weighted problem in the wider bands remains open here.

## Staged growth

At each stage promote two still-unconnected leaves to anchors, adding their pair and every edge to the remaining leaves. Freeze every previous table entry, including unused ones. Minimize the number of symbols at each stage. This is a separate optimization from minimizing bit width or choosing a codebook with future stages in mind.

After normalizing the first row, the unpromoted columns have a common prefix. A promotion requires a three-way antichain in the added coordinates. Two coordinates are insufficient. Three suffice, and in a three-cube the two new anchor tails uniquely determine the third member of such an antichain. All remaining columns are tied again. For odd $n\ge3$ jobs the sequence therefore ends at $1+3(n-1)/2$ symbols. [Forgetting.lean](../proof/Forgetting.lean) proves necessity under the per-stage caps and a matching construction. A one-shot expansion requires just $4+r$ symbols, where $r$ is the least integer with $\binom{r}{\lfloor r/2\rfloor}\ge n-2$, by the unchanged-leaf argument and balanced suffixes.

## Formal statement index

| Lean module | Key declarations | Scope |
| --- | --- | --- |
| [Forgetting](../proof/Forgetting.lean) | `Handoff.exact_iff`, `trace_iff`, `forced_growth`, `append_three` | Two-desk separation, status traces, staged growth |
| [Meaning](../proof/Meaning.lean) | `Meaning.full_iff`, `affected_iff`, `no_unused`, `stale_copy` | Full observable triple and stale receipt |
| [Chains](../proof/Chains.lean) | `Cube.extend_rank`, `distinct` | Symmetric chains and antichain injection |
| [Family](../proof/Family.lean), [Frontier](../proof/Frontier.lean) | `Family.capacity`, `any_selection`, `domination` | Lock, construction, inner pricing reduction |
| [Slots](../proof/Slots.lean), [Optimum](../proof/Optimum.lean), [Boundary](../proof/Boundary.lean) | `Family.exact_slots`, `optimum`, `threshold` | Row budgets and exact end of linear range |
| [Prism](../proof/Prism.lean), [Saturation](../proof/Saturation.lean) | `Prism.fits`, `price_bound` | Second universal lower bound |
| [Review](../proof/Review.lean) | `Review.worked` | A concrete valid 25-job input, two repairs and two impossible budgets |
| [Readings](../proof/Readings.lean) | `Readings.joint`, `Readings.unrestricted` | Simultaneous type and cell thresholds, with and without the shared directory |
| [Routing](../proof/Routing.lean) | `Routing.any_routing` | Matching bound under arbitrary new job-only address maps |
| [Alias](../proof/Alias.lean) | `Spare.attainable` | Exact price with a designated set of spare addresses |
| [Completion](../proof/Completion.lean), [Curve](../proof/Curve.lean), [Width](../proof/Width.lean) | `Upgrade.expand`, `attainable`, `fixed_width` | Matching upper bound, all even sizes, all bit widths |
| [Frontier9](../proof/Frontier9.lean), [Plan](../proof/Plan.lean) | `Frontier9.six_lower`, `seven_lower`, `eight_lower`, `Handoff.five_lower` | Explicit nine-job comparisons |
| [Repair](../proof/Repair.lean), [Billing](../proof/Billing.lean), [Example](../proof/Example.lean) | `Handoff.frontier`, `Billing.certify`, `Instance.minimum` | Exact nine-job weighted optimality |

The symbolic proof does not verify Python execution, live reissuance, completeness of a supplied inventory, or the correctness of a business's interpretation of the input. The independent checker evaluates the exact values appearing in a generated Lean statement. Compare those values with the original inputs.

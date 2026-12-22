# Results and failure cases

All data are synthetic. A check is a deterministic assertion about a specified input. The counts below are neither independent samples nor estimates of real-world error rates.

## A. Two simultaneous messages

For each feasible pair of observations, assign a vector of required outputs indexed by event histories. The output is the verdict, basis and remaining duty. Two histories of the world may share a message pair if all required outputs match. An encoder induces rectangles in the joint observation table. Only feasible entries matter. [The exact separation lemma](../proof/Forgetting.lean) gives necessity and sufficiency even when the output is a whole function of future events.

[The compiler](../handoff.py) enumerates partitions. It discards a local partition only if it already fails with the other desk sending raw labels. It then checks the product of the survivors. [The independent oracle](../oracle.py) enumerates finite bit maps and pairwise separation requirements. The two frontiers agreed on the following five examples and all 728 nonempty 2-by-3 relations with entries absent, dormant zero or dormant one.

| World | Prefix checks | Raw bits | Central bits | Joint optimum | Separately chosen local widths | Local combination |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| Two-roll archive | 42 | 2 | 1 | 1 | 0 + 0 | Fails |
| Release receipts | 258 | 3 | 3 | 3 | 1 + 2 | Exact |
| Depot cycle | 258 | 4 | 3 | 4 | 2 + 2 | Exact |
| Archive with overlap | 105 | 4 | 1 | 1 | 0 + 1 | Fails |
| Full switches | 28 | 2 | 1 | 2 | 1 + 1 | Exact |

Raw sends both labels. Central assumes one desk sees both inputs. Joint minimizes simultaneous fixed-width messages without that privilege. Local picks the first minimum-color partition for each desk separately. Other tie choices may behave differently. In the overlapping archive a one-bit local combination fails even though a different one-bit combination works.

In the diagonal archive a receiver sees the same two messages in worlds A and B. The empty trace and every one-event prefix agree. Withdrawing both front and back reports leaves a reserve in A, while B must be inspected. The joint compiler can put a single bit at either desk. The full lookup file is 2,018 canonical JSON bytes versus 1,230 for that raw fixture. Saving message bits may enlarge the shared artifact. [Full outcomes and witnesses](../results/study.json)

## B. Stable meanings across expansion

Two adjacent anchors and seven leaves give 60 old types. All 144 complete-graph types must be encodable after expansion. We checked both endpoint selections, the empty prefix, four possible first events, and all sixteen two-event sequences. These include duplicate, stale and unrelated events. An independent replay function updates an active-source list. The decoder checks presence of current withdrawals.

| Policy | Final codes | Final status bits | Minimum old types affected |
| --- | ---: | ---: | ---: |
| Allow nine codes | 9 | 4 | 0 |
| Allow eight | 8 | 3 | 2 |
| Allow seven | 7 | 3 | 8 |
| Allow six | 6 | 3 | 12 |
| Five or fewer | — | — | Infeasible |

The nine-job address costs four more bits throughout. The nine-by-eight decoder has 72 raw binary cells before metadata. We record 57,288 prefix comparisons across eleven tables or stages, including two constructions added after the freeze. Stages share many inputs. The six-row classical fresh construction changes 47 types if directly substituted into this old table. The compatible six-row construction changes 12. Row labeling and column orientation matter. The 47 is a property of that particular fresh labeling, not a lower bound for fresh arrays.

- **Planning ahead.** With five original rows instead of four, a planned construction reaches eight total rows without changing the first five. Seven total rows are impossible under that five-row prefix condition. This spends three bits at launch rather than two.
- **Stale-copy failure.** The weighted proposal changes old row 2 at job 6. Old reports (0,6,1,1) and (1,6,0,1) move to row 4. If an old copy still presents code 2 for job 6, two withdrawals expose the difference between ready with a reserve and hold for inspection. No receiver that sees only the ID, code and withdrawals can correctly serve both interpretations. [Machine-checked witness](../proof/Meaning.lean)
- **Weighted optimum.** The [example inventory](../examples/inventory.json) gives the two affected types prices 1 and 2. One unrelated type is protected. The cheapest eligible bill is 3 and is unique among the 28 minimal choices. The proof compares with every complete eight-row decoder. There can be multiple optimal tables for one choice. [Lean instance](../proof/Example.lean)
- **Version control.** If the generation is known, separate old and fresh tables need two and three code bits respectively. A one-bit tag plus a three-bit field costs four bits. Our explicit tag control made 8,568 comparisons.
- **Spare-address control.** With generation knowledge at the address desk, send address 9 for new issues of job 8. Give that alias column 00011111. The six remaining ordinary jobs use distinct weight-two suffixes. Keep the old four rows for addresses 0 through 8. No old type changes. The address field still costs four bits and the code field three. All 2,520 legacy and 6,048 new prefix checks passed. If the address desk lacks generation information this shortcut is unavailable.

### One cell, two reports

Consider the eight-code weighted plan above. Read `(0,6,1,1)` as jobs 0 and 6 with reserve bits 1 and 1. Read `(1,6,0,1)` the same way. Both were originally encoded as 2. The new table still returns 1 for job 0 and 0 for job 1 at that code. But it returns 0 for job 6 where the old table returned 1. After both public reports are withdrawn, the answer for job 6 switches from ready to hold. Code 4 works for either endpoint of both reports in the new table.

- Before selecting the endpoint, there are two affected report types. After selection, only the one physical key `(6,2)` changes. There could be zero or many outstanding copies.
- A different plan uses spare ID 9 for new reports about job 8. For the input in [the test](../tests/test_repair.py), `curve.spare_repair(old, 8, 1)` gives a new report `(0,8,0,1)` code 0 as a valid choice. The new address 9 reads 1. The parked old address 8 still reads 0. Accidentally sending address 8 silently loses the reserve. This constructor makes a different valid choice of alias column from the `00011111` control above.

The address desk needs a reliable way to know which records are new. A directory identifying both addresses as job 8 cannot repair an issuance mistake.

### Staged growth

Fixed IDs, no recall, all old decoder cells frozen, and the fewest codes chosen immediately at each stage. All three constructions were checked on all pairs of each listed size. Fresh is the conventional balanced construction. [Full series](../results/study.json)

| Jobs | Greedy codes | One expansion | Fresh codes | Code bits in that order |
| ---: | ---: | ---: | ---: | --- |
| 9 | 13 | 9 | 6 | 4 / 4 / 3 |
| 33 | 49 | 11 | 8 | 6 / 4 / 3 |
| 65 | 97 | 12 | 10 | 7 / 4 / 4 |
| 129 | 193 | 14 | 11 | 8 / 4 / 4 |

The 129-job case also requires an eight-bit address. Its 193 versus 14 code values become 16 versus 12 total wire bits including that address. The full lookup tables have different sizes. This comparison measures the effect of changing the schedule. We did not measure runtime speed or production gains.

## Extensions and counterexamples

- [Scaling evidence](../results/scaling.json) checks all 59,624 location choices across five small inner-band sizes, including 53,760 choices at ten leaves. Row permutations and signs varied by subset, not every orientation crossed with every choice. Twelve larger constructions include 1,718 total jobs.
- [Separate row budgets](../results/outer.json) test every minimum-size one-edit location request for two extra rows and two through six leaves. A further twelve instances exercise wider capacities. A price of 204 for the best six-type plan versus 8 for an eight-type plan refutes unrestricted price claims for the minimum-type solver.
- [Full cost curve](../results/curve.json) checks every feasible size at 4, 6, 8 and 10 rows, selected boundary sizes at 12 and 14, and the first infeasible size for each row count. It compares the constructive charge with the formula. The largest complete saturated table tested has 1,716 jobs, 14 rows and a bill of 4,168 types.
- **Independent six-row optimum.** Enumerate all 64 possible columns for each anchor, allowing any old changes. Of their ordered pairs, 1,560 cover all four assignments. For each pair enumerate compatible leaf cliques up to complement. Leaves have identical old prefixes in this control, so choose the cheaper orientation independently. The search visited 168,960 cliques including empty ones, counted separately by anchor pair. For 1 through 8 leaves its minima were 0, 0, 2, 4, 6, 8, 12 and 16. None larger fit. [Search implementation](../oracle.py)
- **Negative proof controls.** The verifier requires rejection of an underpriced bill, a decoder with no coverage, a valid but suboptimal 56-unit alternative and a false 35-type bound at 25 jobs. It also checks a second inventory with protected types and nine generated bit-budget instances.

### Spare addresses

[Spare.attainable](../proof/Alias.lean) proves that $p$ new addresses reduce the charge to the stable-ID price for $p$ fewer jobs. The capacity test still uses the full job count. [curve.spare_repair](../curve.py) builds a physical table and the new address list. A separate test checked all 561 pairs of job count and allowed spare count from 3 to 35 jobs at eight codes, with a seeded four-row input for each job count. It read the old IDs literally, checked the parked entries, counted damaged types and checked coverage via new addresses. Even 33 spares could not make 36 jobs feasible. The test covers all those sizes and spare counts. The theorem covers all valid inputs under this rule.

### Enumerating every four-row nine-job input

The supplemental [exhaustive check](../exhaust_nine.py) enumerates all 24 orders of the four anchor pairs. It directly tests all 16 binary columns for compatibility with both anchors. Exactly two qualify per order. Independent choices at seven leaf positions give $24 \times 2^7 = 3072$ original tables. For each one it builds upgrades with six and eight codes, with zero to six spares. All 43,008 plans meet the expected charge and cover every new pair. The test checks 1,548,288 pairs and 2,580,480 old type readings across these plans. The release check also compares 1,548,288 individual old cells and verifies both generations of the job directory on every plan. These counts include repeated work on related inputs. The test enumerates original tables and checks one constructed solution per setting. Universal optimality comes from the Lean lower bound.

### Arbitrary new address maps

[Routing.any_routing](../proof/Routing.lean) proves that a full remapping under the same job-only address rule cannot improve the optimum. The 561 checks above exercise the simple attaining design. The converse quantifies over every allowed remapping in Lean. For 25 jobs and seven spares, the verifier checks the threshold of 20 and rejects 19. See the [argument](THEORY.md#what-if-every-job-can-move).

## Experiment history

The primary [protocol](../PROTOCOL.md) was recorded after mathematical exploration and before implementation and scoring. This is a discovery exercise. It was neither independently registered nor a blind observational study. Subsequent questions were logged separately in [first extension](EXTENSION.md), [row limits](ROW_CAP.md), [saturation](SATURATION.md), [spare addresses](ALIAS.md), [arbitrary remapping](ROUTING.md) and [physical readings](READINGS.md). Their hashes are checked by [verify.py](../verify.py). These records distinguish changes in scope. Hashes alone cannot establish timing or priority.

### Design challenges

| Challenge | Disposition |
| --- | --- |
| Solara proposed testing a hidden reserve with two independent withdrawals and comparing against standard arrays. | The example and the ordinary fresh baseline are included. The reserve story is an interpretation of an exact array problem. |
| Claude Code questioned independent local decisions, copy recall and a missing seven-code alternative. | Retained failed local mergers, made generation ambiguity explicit, and checked the seven-code upper and lower bounds. |
| Gemini suggested staged growth, a spare-ID exception, and adversarial edits of anchors. | Added staged and alias controls. The converse permits arbitrary edits. Equal weights are confined to the construction. |
| Could a pricing solver optimize the wrong thing? | Retained the 204 versus 8 failure and separated the two objectives. |

During release review all three reviewers questioned what was being counted. This led to the additional joint theorem, a nonempty input construction, the failed issuance example and a sixth rejected proposal. At 25 jobs and seven spares, ten readings suffice and nine are impossible even at a budget of twenty affected types.

The consultations informed the design. No external referee or model is claimed to have reviewed and signed off on the finished theorem.

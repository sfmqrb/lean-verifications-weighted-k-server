# Weighted k-Server Beyond Uniform Metrics

This Lean 4 project accompanies the 15-page manuscript by Sajad Faghfoor Maghrebi and Felix Zhang. It proves Theorems 1.1, 1.2 and 1.3 over Mathlib metric spaces, with real weights, arbitrary finite request lists and no additive constant. The space itself need not be finite. The formal results are existence theorems for deterministic online strategies. Some constructions use classical choice. This project makes no claim about running time or computability.

## Verification record

The clean Lake build passed with warnings treated as errors. Lean checked 106 project modules plus the audit file. The second kernel pass replayed 2,265 distinct theorem declarations, including generated lemmas. The axiom report counts 2,278 entries because 13 identical generated declarations occur in more than one module. The proofs use no project axioms or placeholders. The alignment audit passed 114 dependency checks across nine theorem entry points. The only foundational axioms found were `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

1. Read `Policies.lean`, especially `Paper.one_policy`. The ratio and a single response function are chosen before the space, weights, initial configuration and requests. The only information about the sequence supplied at time t is the prefix through t. The expression for the weighted distance is written out in full.
2. Read `Paper.lean` and `Uniform.lean` for the main statements in compact form. `Expanded.lean` gives the single-heavy-label version with the prefix calls and sum of weighted distances written out.
3. Read `review/Statements.txt` to inspect Lean's printed definitions and theorem types without installing the toolchain. The commands producing this file are in `review/Statements.lean`.

### The three main claims

| Paper | Lean entry points | Content |
| --- | --- | --- |
| 1.1 | `Paper.theorem_1_1`, `Paper.prefix_bound`, `Paper.one_policy` | One universal ratio below 2^102 for three positive ordered weights. Both paths start at O. The bound holds against every serving offline route, including routes costing zero. |
| 1.2 | `Paper.theorem_1_2`, `Paper.one_heavy_prefix`, `Paper.one_heavy_policy` | For k ≥ 1 the ratio is chosen before the space and the weights. Its base-two logarithm is at most k²/2 + 4k log₂(k+1) + 14k. The spread version multiplies the ratio by ψ. |
| 1.3 | `Paper.theorem_1_3`, `Paper.theorem_1_3_rate`, `Paper.policy_equivalence`, `Paper.policy_rate` | For a fixed family and k ≥ 2, the two uniform bounds exist together. The start-up bound yields a new strategy with ratio RSS(c, k!+1). |

In 1.2 the server with an exceptional weight may have any label. A common R works for all spreads, and the witness policy in the spread version may depend on ψ. In 1.3 a family is a predicate on a point type, distance function and vector of labelled weights. A minimum-weight index implements the paper's first label, including ties. Theorem 1.3 is an equivalence. For arbitrary k and arbitrary weights it does not establish the start-up hypothesis.

### Examples in the introduction

- In `Alternating.lean`, `Paper.Alternating.two_routes` checks the light shuttle and the heavy move for three points at pairwise distance one. The light starts at a and the heavy at c. Requests alternate from b. For a positive length n and a real W > 1, `alternating_opt` gives the exact minimum min(n,W). The lemma `no_common_first_move` shows that a route costing at most W on a word longer than W must pay more than one on its first move. For comparison, `colocated_opt` shows why starting both servers at a would make the minimum one for every nonempty word.
- `SharpCount.light_positive` and `SharpCount.subgroup` in `SharpCount.lean` justify the example with k distinct points. A stationary configuration serves them for free, while k−1 freely placed unit servers have positive cost.
- `Paper.ExampleGap.four_requests` in `ExampleGap.lean` checks the two exact optima for the requests 0, 1, V+2, V+3 on the real line, for every real V ≥ 1. Two unit servers cost 2. With weights 1 and V the optimum is V+1.

## What the definitions require

- `Online.Strategy R S` is a function from request lists to states. `Online.Valid` requires the prescribed initial state on the empty list and service of each newest request. `Online.responses` evaluates the same function on successive prefixes. `Online.cost_responses` proves the accounting identity.
- A serving list satisfies `List.Forall₂` with the request list. This forces the same length, order and pointwise service. A label must be at the requested point. The distance adds the weighted moves of all labels, including the first move from the specified start.
- `Online.Strict` compares against every such list from the same start. `Online.LightBound` compares against two lists for the same requests. The first uses the given weights and start. The second uses exactly k−1 unit servers, with an independently chosen free start. Neither list is supplied to the online policy.
- `Game.lean` proves equivalence to attained minima in the path formulation. `Product.lean` and `ProductFree.lean` establish attainment for the products used here. The terminal move in a work function is charged. There is no forced terminal move in ordinary service cost.
- `Phase.Independent` uses strict separation. Equality falls on the dependent side. Several internal lemmas also apply to pseudometrics. The public results use ordinary `MetricSpace` instances on `X : Type`.

## Supporting results

The table connects each numbered result to its formal proof. The following section explains the remaining differences in presentation.

| Paper | Main Lean declarations and files |
| --- | --- |
| Lemma 2.1 and (2.1) | `Online.product_separation_full` and `Online.product_independent_full` include starts and terminal endpoints. `Paper.single_free` identifies the free one-server optimum. `Paper.equation_2_1` proves shortcutting. |
| Theorem 2.2 | `Online.Restart.strategy` constructs the restart rule given the input algorithms. `Online.transform` gives the strict guarantee. `Paper.rss_upper_exp` uses the exponential estimate in the text, including `Paper.exp_constant` for 25e² < 185. |
| Remark 2.3 | `Online.LexJump.jump_spec`, `jump_eq`, `remark_2_3` and `run_correct` in LexJump and LexReplay verify the first-appearance tie-break, the prefix replay and its transition and accounting invariants. Locality compares two metrics on the same named point types agreeing on the revealed points. |
| Lemmas 2.4 and 2.5 | `Online.doubling_of_opt`, `Online.combine` and `Online.Combine.pick_snoc` cover zero optimum, budget restarts, permanent failures and retaining a surviving candidate across scale changes. |
| Lemma 3.1 | `FlowLink.splice` and `FlowGroup.lemma31` give the circulation and the splicing bound. `FlowGroup.exact_reduction` uses the chosen subgroup throughout. `FlowGroup.finite_support` and `FlowGroup.lift_strategy` handle representatives. `SharpCount.subgroup` proves the obstruction with one fewer orbit. |
| Section 3.1 | `HeavyServer.disconnected` runs all connected components in parallel. `HeavyServer.connected_price` handles the connected case. `Paper.Exact.one_heavy` and `rounded_heavy` use the real recurrence U, indexed by the number of light servers. `Paper.Exact.adjacent_ratio`, `telescope` and `log_bound_direct` give the logarithmic estimate used by `Paper.theorem_1_2`. |
| Theorem 4.1 and Proposition 4.2 | `Paper.theorem_4_1`, `Paper.proposition_4_2` and `Paper.sharp_threshold`. For a positive population M and a miss budget g the exact condition is M ≥ 8g+1. At the boundary both V and the four-point set may vary. The example permits competitors anywhere on the real line. |
| Lemma 4.3 | `RealSplice.splice21` and `PairBridge.splice21_cost` prove the 21-state reduction with factor 14 using cumulative real movement, the nine-walker branch and the two-chain branch. |
| Lemma 5.1 and Theorem 5.2 | `Bypass.twoCoordinateSplicing` and `Online.LexBalance.theorem_5_2` cover distinct coordinate spaces, optional names, revealed points and the ratio 44,800. |
| Definition 5.3 and Theorem 5.4 | `Online.Star.Full`, `Segment`, `Hidden`, `Bound` and `theorem_5_4_exact` cover the reset grammar, arbitrary segments, eligible slot masks, hidden prices and the ratio 17,203,212,800. `Online.By.Lex.competitive` uses the three projected candidates and the two levels of lexicographic transformation. |
| Definition 6.1 and Proposition 6.2 | `PairBridge.hit3S`, `PairBridge.Anchor.active` and `Paper.proposition_6_2` specify the restricted service problem. `PairBridge.Anchor.Env.star_policy` supplies a policy valid on all inputs. Only the cost guarantee is conditional on the budget. `physical_run` verifies the reset sequence and the cost of the observed star. |
| Lemmas 6.3 and 6.4 | `PairBridge.Shared.choice_exact` and `PairBridge.HeavyPair.cases_heavy` give the candidate comparisons. `ServerCover.Travel.SideExact.switch_price` and `endpoint_price` give the two branches of `PairBridge.splice5_cost`. |
| Theorem 6.5 and conclusion | `Paper.theorem_6_5`, `PairBridge.side_budget`, `PairBridge.near_budget`, `PairBridge.three_result` and `Paper.three_general` discharge the restricted and unrestricted cases and scale the weights. `Ratios.exact_ratios` checks the arithmetic independently. |

### How the proof follows the paper

The flow network has total capacity n+k on each large arc. A required arc is represented by one fixed unit and n+k−1 optional units. The proof distinguishes the heavy label even when all weights coincide. Theorem 1.3 uses the trivial subgroup, which preserves all labels.

The weighted splicing proof in `WeightedReal.lean` and `WeightedRoutes.lean` works directly with real lengths and weights. The finite support in the ball argument contains the requests and input positions. The ambient metric can be infinite. The integer paths used for the four-point lower bound are separate from the real upper bound.

Theorem 5.4 and the anchored construction use the lexicographic policy on metrics. The anchor code stores a revealed leaf as its gap number together with its price. `StarMetric.lean` proves that this encoding preserves distances. `AnchorTable.lean` reconstructs a consistent price table for each observed history. The table is used in the proof only. Internal statements about pseudometrics also allow zero distance between distinct points and have an additional simulation case.

### Differences in presentation

- Lemma 2.4 charges every phase twice for a coefficient of 8a. Lean accounts for the last phase separately, obtains 6a and weakens this to the stated 8a.
- Theorem 4.1 uses a running balance in Lean to account for jumps between pins. The manuscript charges the same costs over intervals.
- In Theorem 5.4 the offline comparison can retain just the needed bit visits and shortcut unused movement. The paper describes full marked gaps. The leaf is constant within a gap.
- In Proposition 6.2 the paper sends the offline bit to the leaf at the beginning of a gap that needs it. `PairBridge.Anchor.Env.compareA` waits for the first request missed by both copied slots. The separate lemmas `Online.Star.early_service` and `Online.Star.gap_timing` in `GapTiming.lean` verify that the earlier visit preserves service and costs the same for any common continuation. This covers both a later reset and the final partial gap. The online policy is unchanged.

`review/Alignment.lean` checks that the named arguments occur among the dependencies of the listed results. See `review/Alignment.log` for the actual matches. The check traverses both statements and proof terms. It cannot decide whether a natural-language claim has the intended formal meaning. The formal results concern the mathematics. Bibliography, priority, authorship and open questions are outside their scope.

`review/Independence.lean` checks that the main results and three corresponding policy formulations have no dependency in the namespace of the opening example. Each check also requires a known dependency as a positive control.

Optional independent tests run with `python3 review/SpotChecks.py` and only the Python standard library. They check the ratios with exact rational arithmetic and solve small offline instances by dynamic programming. The outputs in `review/SpotChecks.txt` record the tested ranges. The finite tests supplement the general proofs.

## Reproduce the checks

Use Lean and Mathlib v4.19.0. The project pins the toolchain and dependency revisions. With Git and Lean's elan installed, run `sh review/Check.sh` from the extracted project directory. To run the verification steps individually, use

```sh
lake exe cache get $(cat review/MathlibImports.txt)
lake build
lake env lean -DwarningAsError=true Verify.lean
lake env lean -DwarningAsError=true review/Statements.lean
lake env lean -DwarningAsError=true review/Alignment.lean
lake env lean -DwarningAsError=true review/Independence.lean
lake env lean --run review/Replay.lean
```

The first command downloads the relevant Mathlib cache. Internet access is needed to obtain missing dependencies. The supplied build used a clean project build directory. We supplied local copies of the pinned dependencies to Lake via its package override after the default ProofWidgets download failed. The distribution keeps the original manifest and uses the standard download command. The ZIP contains source and verification records. It omits compiler binaries, dependency caches and project build products.

`Verify.lean` imports every proof module and traverses the dependencies of its safe declarations. It rejects additional axioms, including `sorryAx`. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. Per-theorem reports for the main entry points follow the project audit.

`review/Replay.lean` loads the external libraries into a fresh base environment. It then submits the project declarations to Lean's kernel in dependency order. Lean's replay skips unsafe implementation code and partial definitions. The script checks that every theorem was replayed. Repeated compiler-generated equation lemmas are counted once only after matching the name, type, body and universe parameters. This is a second pass through the same Lean kernel.

The `review` directory includes the build log, printed statements, axiom report, dependency checks, replay log and tool versions. The logs count generated lemmas as well as authored results. `SHA256SUMS` covers the distributed files other than itself. To check file integrity before building, run `sha256sum -c SHA256SUMS`.

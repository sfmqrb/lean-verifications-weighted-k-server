import Verify

/-!
Check that selected arguments actually contribute to the indicated theorems.
Each check traverses the constants used in the statement and proof, including
the bodies of other theorems. These checks supplement review of the mathematical
meaning. They do not infer an interpretation of the written manuscript.
-/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let realSplice := [`RealSplice.weightedSplicing, `WeightedReal.routes,
    `WeightedReal.weightedSplicing, `WeightedReal.follow, `WeightedReal.withoutPins,
    `WeightedReal.bestBall, `WeightedReal.lightCharge]
  let flow := [`FlowGroup.exact_reduction, `FlowGroup.project_startup, `FlowGroup.lemma31,
    `FlowLink.splice, `FlowLink.wide, `FlowGroup.lift_strategy, `Online.Restart.strategy]
  let bypass := [`Online.By.Lex.competitive, `Online.By.Lex.invariant,
    `Online.LexBalance.competitive, `Online.LexBalance.invariant, `Online.LexJump.m3,
    `Online.By.candidates, `Online.By.beta_splice, `Online.By.beta_compare,
    `Online.Combine.pick_snoc, `Online.LexJump.remark_2_3]
  let anchor := [`PairBridge.Anchor.Env.star_policy, `PairBridge.Anchor.Env.comparator,
    `PairBridge.Anchor.Env.compareA, `PairBridge.Anchor.Env.policy_snoc]
  let side := [`PairBridge.splice5_cost, `ServerCover.Travel.SideExact.side_splice,
    `ServerCover.Travel.SideExact.switch_price, `ServerCover.Travel.SideExact.endpoint_price]
  let tests : List (Name × List Name) := [
    (`Paper.theorem_1_1, [`PairBridge.Shared.choice_exact, `PairBridge.HeavyPair.cases_heavy,
      `RealSplice.splice21, `PairBridge.splice21_cost] ++ realSplice ++ side ++ anchor ++ bypass),
    (`Paper.theorem_1_2, [`Paper.Exact.theorem_1_2, `Paper.Exact.one_heavy,
      `Paper.Exact.rounded_heavy, `Paper.Exact.log_bound_direct, `Paper.Exact.recurrence,
      `Paper.Exact.telescope, `Paper.Exact.adjacent_ratio, `Paper.rss_upper_exp, `Paper.exp_constant,
      `FlowGroup.heavy_reduction, `FlowGroup.heavy_amount, `HeavyServer.disconnected,
      `HeavyServer.group_paths, `HeavyServer.parallel_cost, `HeavyServer.connected_price] ++ flow),
    (`Paper.theorem_1_3, [`Paper.theorem_1_3_rate, `FlowGroup.labelled_reduction] ++ flow),
    (`Paper.theorem_4_1, realSplice),
    (`Paper.proposition_4_2, [`Sharp.blockChoice_all_links, `Sharp.shuttle_all_links]),
    (`Online.LexBalance.theorem_5_2, [`Online.LexBalance.competitive, `Online.LexBalance.invariant]),
    (`Online.Star.theorem_5_4_exact, [`Online.Star.algorithm_local] ++ bypass),
    (`Paper.proposition_6_2, anchor ++ bypass),
    (`Paper.theorem_6_5, side ++ anchor ++ bypass)]
  let mut n := 0
  for (root, required) in tests do
    unless env.contains root do throwError "Missing theorem {root}"
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    for dep in required do
      unless env.contains dep && s.visited.contains dep do
        throwError "Missing dependency {dep} in {root}"
      n := n + 1
    logInfo m!"{root} uses {required}"
    for old in [`WeightedSplice.weightedSplicing, `Transfer.splice21, `WalkerTransfer.discrete,
        `WalkerTransfer.weighted, `Online.Star.radial_lift, `Online.Universal.theorem_5_2,
        `Paper.Exact.rate_le, `Online.heavyRate_log] do
      if s.visited.contains old then throwError "Unexpected alternative {old} in {root}"
  logInfo m!"Verified {n} dependency checks for {tests.length} theorem entry points."

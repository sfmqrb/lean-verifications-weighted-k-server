import Verify
/- This file displays definitions and types from the compiled development.
   It introduces no hypotheses or declarations. -/

-- Main results
#check Paper.theorem_1_1
#check Paper.theorem_1_2
#check Paper.theorem_1_3
#check Paper.theorem_1_3_rate
#print Paper.ratio
#print Online.RSS

-- Basic semantics
#print ServerCover.Label
#print Online.Strategy
#print Online.Valid
#print Online.serves
#print Online.weighted
#print Online.walk
#print Online.responses
#print Online.costRev
#print Online.cost
#print Online.Strict
#print Online.LightBound
#print Paper.Family
#print Paper.Uniform
#print Paper.UniformStartup
#check Online.cost_responses
#check Online.responses_serve
#check Online.opt_iff_route
#check Online.free_iff_route
#check Online.strict_iff
#check Online.light_iff
#check Online.strict_lazy

-- Equivalent direct readings and global policy selectors
#check Paper.prefix_bound
#check Paper.one_heavy_prefix
#check Paper.one_policy
#print Paper.Policy
#print Paper.StrictPolicy
#print Paper.StartupPolicy
#check Paper.one_heavy_policy
#check Paper.policy_rate
#check Paper.policy_equivalence

-- Section 2
#print Phase.Independent
#print Online.Regular
#print Online.Startup
#check Online.product_regular
#check Online.product_independent_full
#check Paper.single_free
#check Paper.equation_2_1
#check Online.transform
#check Online.Restart.strategy
#check Paper.rss_upper
#check Paper.exp_constant
#check Paper.rss_upper_exp
#check Online.LexJump.opt_eq
#check Online.LexJump.jump_spec
#check Online.LexJump.jump_eq
#check Online.LexJump.remark_2_3
#check Online.LexJump.run_correct
#check Online.doubling
#check Online.doubling_of_opt
#check Online.combine
#check Online.Combine.pick_snoc

-- Section 3
#print FlowGroup.amount
#check FlowGroup.lemma31
#check FlowGroup.lift_strategy
#check FlowGroup.finite_support
#check SharpCount.subgroup
#check SharpCount.lights
#print FlowLink.wide
#check FlowLink.splice
#check FlowGroup.exact_reduction
#check FlowGroup.heavy_reduction
#check FlowGroup.labelled_reduction
#check HeavyServer.cut_iff_components
#check HeavyServer.group_paths
#check HeavyServer.parallel_cost
#check HeavyServer.disconnected
#print Paper.Exact.U
#check Paper.Exact.recurrence
#check Paper.Exact.mono
#check Paper.Exact.adjacent_ratio
#check Paper.Exact.log_bound_direct
#check Paper.Exact.one_heavy
#check Paper.Exact.rounded_heavy
#check Paper.Exact.theorem_1_2
#check FlowGroup.reduction
#check PairBridge.Shared.choice_exact

-- Section 4
#print WeightedSplice.Frame
#print RealWalker.misses
#print Paper.walkerCost
#print Paper.WalkerOpt
#check Paper.Alternating.two_routes
#check Paper.Alternating.alternating_opt
#check Paper.Alternating.no_common_first_move
#check Paper.Alternating.colocated_opt
#check Paper.ExampleGap.four_requests
#check Paper.theorem_4_1
#check Paper.proposition_4_2
#check Paper.sharp_threshold
#check WeightedReal.routes
#check RealSplice.weightedSplicing
#check RealSplice.splice21
#check PairBridge.splice21_cost

-- Section 5
#check Bypass.twoCoordinateSplicing
#check Online.LexBalance.theorem_5_2
#check Online.LexBalance.invariant
#check Online.LexJump.m3
#check Online.By.beta_splice
#check Online.By.beta_compare
#print Online.By.candidates
#check Online.By.Lex.competitive
#check Online.By.Lex.invariant
#print Online.Star.Request
#print Online.Star.Full
#print Online.Star.Segment
#print Online.Star.Hidden
#print Online.Star.serve
#print Online.Star.Bound
#check Online.Star.theorem_5_4
#check Online.Star.theorem_5_4_exact
#check Online.Star.algorithm_local

-- Section 6
#print PairBridge.hit3S
#print PairBridge.three
#print PairBridge.Anchor.active
#check PairBridge.Anchor.Env.observation
#check PairBridge.Anchor.Env.ordinary_hidden
#check PairBridge.Anchor.Env.star_policy
#check PairBridge.Anchor.Env.policy_snoc
#check PairBridge.Anchor.Env.comparator
#check Online.Star.early_service
#check Online.Star.gap_timing
#check Paper.proposition_6_2
#check PairBridge.Shared.light_choice
#check ServerCover.Travel.SideExact.switch_price
#check ServerCover.Travel.SideExact.endpoint_price
#check PairBridge.splice5_cost
#check Paper.theorem_6_5
#check PairBridge.final_ratio
#check Ratios.exact_ratios

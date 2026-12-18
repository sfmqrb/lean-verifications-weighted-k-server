import Lean
import Alternating
import BypassStar
import Constants
import Direct
import ExampleGap
import Expanded
import GapTiming
import Policies
import ProductSeparation
import WalkerThreshold

/- Audit every safe declaration in the project, using Lean's dependency collector
   with a shared visited set. Reject nonstandard axioms and placeholders. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`Alternating, `AnchorBound, `AnchorCompare, `AnchorDefs, `AnchorFull, `AnchorOnline, `AnchorReal, `AnchorStream, `AnchorTable, `BasicServer, `BitMerge, `Budgets, `Bypass, `BypassCompare, `BypassFree, `BypassLex, `BypassModel, `BypassOnline, `BypassStar, `BypassTrace, `Candidates, `Chains, `Circulation, `Compression, `Constants, `Cover, `Decompose, `Direct, `Envelope, `ExactRate, `ExampleGap, `Expanded, `Flow, `FlowCodes, `FlowCost, `FlowExact, `FlowGroup, `FlowLink, `FlowQuotient, `FlowSupport, `Gain, `Game, `GapTiming, `Gates, `HeavyBudget, `HeavyMain, `HeavyPair, `IntegralFlow, `Journey, `Lazy, `LexBalance, `LexCompetitive, `LexEncode, `LexJump, `LexReplay, `MetricModel, `Model, `OneHeavyStep, `OnlineCombine, `OnlineDoubling, `OnlinePhase, `Orbit, `Outer, `OuterBridge, `Pair, `PairBridge, `Paper, `PaperRate, `Phase, `PhaseHistory, `Policies, `Pools, `Product, `ProductFree, `ProductSeparation, `RealOuter, `RealSharp, `RealSplice, `RealWalker, `RealWalkers, `Reduction, `Servers, `Shared, `SharedExact, `Sharp, `SharpCount, `SideBridge, `SideBudget, `SideDefs, `SideExact, `Star, `StarMetric, `TargetBudget, `ThreeResult, `Trace, `Transfer, `Transform, `TwoCompetitive, `Uniform, `WalkerPaper, `WalkerThreshold, `WalkerTransfer, `Weighted, `WeightedReal, `WeightedRoutes, `Work]
  let mut tested := 0
  let mut st : CollectAxioms.State := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for md in modules do
    let some i := env.header.moduleNames.findIdx? (· == md) |
      throwError "Missing module {md}"
    for c in env.header.moduleData[i]!.constants do
      if let .axiomInfo v := c then
        unless v.isUnsafe do throwError "Project axiom {v.name}"
      unless c.isUnsafe do
        let (_,s) := ((CollectAxioms.collect c.name).run env).run st
        st := s
      if c.isTheorem then tested := tested + 1
  for a in st.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  logInfo m!"Checked {tested} theorem declarations across {modules.length} modules, including generated lemmas. Axioms: {st.axioms}"

#print axioms Paper.theorem_1_1
#print axioms Paper.prefix_bound
#print axioms Paper.theorem_1_2
#print axioms Paper.Exact.theorem_1_2
#print axioms Paper.theorem_1_3
#print axioms Paper.theorem_1_3_rate
#print axioms Paper.Alternating.two_routes
#print axioms Paper.Alternating.alternating_opt
#print axioms Paper.Alternating.no_common_first_move
#print axioms Paper.Alternating.colocated_opt
#print axioms Paper.ExampleGap.four_requests
#print axioms Paper.theorem_4_1
#print axioms Paper.proposition_4_2
#print axioms Paper.sharp_threshold
#print axioms Online.LexBalance.theorem_5_2
#print axioms Online.Star.theorem_5_4
#print axioms Online.Star.theorem_5_4_exact
#print axioms Online.By.Lex.invariant
#print axioms Online.LexBalance.invariant
#print axioms Paper.Exact.log_bound_direct
#print axioms FlowGroup.exact_reduction
#print axioms HeavyServer.disconnected
#print axioms RealSplice.splice21
#print axioms PairBridge.Anchor.Env.star_policy
#print axioms ServerCover.Travel.SideExact.side_splice
#print axioms Online.Star.early_service
#print axioms Online.Star.gap_timing
#print axioms Paper.proposition_6_2
#print axioms Paper.theorem_6_5
#print axioms Paper.one_policy
#print axioms Paper.one_heavy_policy
#print axioms Paper.policy_rate
#print axioms Paper.policy_equivalence
#print axioms Online.LexJump.jump_spec
#print axioms Online.LexJump.jump_eq
#print axioms Online.LexJump.remark_2_3
#print axioms Online.LexJump.run_correct

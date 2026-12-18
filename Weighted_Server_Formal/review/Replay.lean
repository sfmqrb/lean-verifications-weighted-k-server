import Lean
import Lean.Replay

/- Load only dependency modules into the base environment. Replay every
   project declaration using Lean's kernel. No project .olean is trusted
   as an input to the base environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let external : Array Name := #[`Mathlib.Algebra.BigOperators.Ring.Finset, `Mathlib.Algebra.Order.BigOperators.Group.Finset, `Mathlib.Algebra.Order.Floor.Ring, `Mathlib.Analysis.SpecialFunctions.Log.Base, `Mathlib.Data.Finset.Card, `Mathlib.Data.Finset.Max, `Mathlib.Data.Fintype.Card, `Mathlib.Data.Fintype.EquivFin, `Mathlib.Data.Fintype.Perm, `Mathlib.Data.Fintype.Pi, `Mathlib.Data.List.Chain, `Mathlib.Data.List.Permutation, `Mathlib.Data.NNReal.Basic, `Mathlib.Data.Real.Archimedean, `Mathlib.Data.Real.Basic, `Mathlib.GroupTheory.Index, `Mathlib.Order.Fin.Basic, `Mathlib.Order.PiLex, `Mathlib.Tactic.FieldSimp, `Mathlib.Tactic.FinCases, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.Positivity, `Mathlib.Tactic.Ring, `Mathlib.Topology.Instances.Real.Lemmas, `Mathlib.Topology.MetricSpace.Defs, `Std]
  let modules : Array Name := #[`Alternating, `AnchorBound, `AnchorCompare, `AnchorDefs, `AnchorFull, `AnchorOnline, `AnchorReal, `AnchorStream, `AnchorTable, `BasicServer, `BitMerge, `Budgets, `Bypass, `BypassCompare, `BypassFree, `BypassLex, `BypassModel, `BypassOnline, `BypassStar, `BypassTrace, `Candidates, `Chains, `Circulation, `Compression, `Constants, `Cover, `Decompose, `Direct, `Envelope, `ExactRate, `ExampleGap, `Expanded, `Flow, `FlowCodes, `FlowCost, `FlowExact, `FlowGroup, `FlowLink, `FlowQuotient, `FlowSupport, `Gain, `Game, `GapTiming, `Gates, `HeavyBudget, `HeavyMain, `HeavyPair, `IntegralFlow, `Journey, `Lazy, `LexBalance, `LexCompetitive, `LexEncode, `LexJump, `LexReplay, `MetricModel, `Model, `OneHeavyStep, `OnlineCombine, `OnlineDoubling, `OnlinePhase, `Orbit, `Outer, `OuterBridge, `Pair, `PairBridge, `Paper, `PaperRate, `Phase, `PhaseHistory, `Policies, `Pools, `Product, `ProductFree, `ProductSeparation, `RealOuter, `RealSharp, `RealSplice, `RealWalker, `RealWalkers, `Reduction, `Servers, `Shared, `SharedExact, `Sharp, `SharpCount, `SideBridge, `SideBudget, `SideDefs, `SideExact, `Star, `StarMetric, `TargetBudget, `ThreeResult, `Trace, `Transfer, `Transform, `TwoCompetitive, `Uniform, `WalkerPaper, `WalkerThreshold, `WalkerTransfer, `Weighted, `WeightedReal, `WeightedRoutes, `Work]
  let base ← importModules (external.map (fun n => {module := n})) {}
  let all ← importModules (modules.map (fun n => {module := n})) {}
  let mut checked := base
  let mut proofs := 0
  let mut repeated := 0
  let mut count := 0
  -- Replay in import order. A fresh elaboration namespace for each
  -- module preserves distinct private names with identical user names.
  -- All kernel declarations from previous modules are retained.
  let indices ← modules.mapM (fun md => do
    let some i := all.header.moduleNames.findIdx? (· == md) | throw (IO.userError s!"missing {md}")
    return i)
  for i in indices.qsort (· < ·) do
    let md := all.header.moduleNames[i]!
    if !modules.contains md then continue
    let mut data : Std.HashMap Name ConstantInfo := {}
    for c in all.header.moduleData[i]!.constants do
      if let some prev := checked.toKernelEnv.find? c.name then
        -- Lean may generate identical equation lemmas in sibling modules.
        unless prev.isTheorem && c.isTheorem && prev.type == c.type &&
            prev.value? == c.value? && prev.levelParams == c.levelParams do
          throw (IO.userError s!"unexpected name collision {c.name}")
        repeated := repeated + 1
        continue
      if c.isTheorem then proofs := proofs+1
      data := data.insert c.name c
    let verified ← Lean.Environment.replay data checked
    checked := Lean.Environment.ofKernelEnv verified.toKernelEnv
    for (name,ci) in data.toList do
      if ci.isTheorem && (checked.toKernelEnv.find? name).isNone then
        throw (IO.userError s!"missing replayed theorem {name}")
    count := count+1
    IO.println s!"Replayed {md}"
  if count != modules.size then throw (IO.userError "some modules missing")
  IO.println s!"Identical generated theorem declarations already replayed: {repeated}."
  IO.println s!"Kernel replay succeeded for {count} project modules and {proofs} theorem declarations (including generated lemmas)."

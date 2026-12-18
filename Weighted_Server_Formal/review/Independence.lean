import Verify

/- Traverse the main statements and proof terms. Reject any connection to
   the opening illustration, any placeholder, or any extra foundational axiom.
   As a positive control require that each policy also uses the main proof
   or its underlying reduction. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let illustration := `Paper.Alternating.two_routes
  unless env.contains illustration do throwError "Missing illustration"
  let (_, exampleState) := ((CollectAxioms.collect illustration).run env).run {}
  unless exampleState.visited.contains `Paper.Alternating.requests do
    throwError "Positive control failed for the opening example"
  let tests := [
    (`Paper.theorem_1_1, `PairBridge.splice21_cost),
    (`Paper.one_policy, `Paper.theorem_1_1),
    (`Paper.theorem_1_2, `Paper.Exact.theorem_1_2),
    (`Paper.one_heavy_policy, `Paper.theorem_1_2),
    (`Paper.theorem_1_3, `Paper.theorem_1_3_rate),
    (`Paper.policy_equivalence, `Paper.policy_rate)]
  for (root, control) in tests do
    unless env.contains root && env.contains control do throwError "Missing {root} or {control}"
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    unless s.visited.contains control do throwError "Positive control failed for {root}"
    for a in s.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {root}"
    for name in s.visited do
      if Name.isPrefixOf `Paper.Alternating name then
        throwError "Opening illustration dependency {name} in {root}"
    logInfo m!"{root} uses {control} and has no dependency in Paper.Alternating."

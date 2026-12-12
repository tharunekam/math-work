import Owner36Adaptive25G00Data
import Owner36LookupBlocks
import Lean.Elab.Tactic.Decide
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.AppBuilder

/-!
Diagnostic only: expose the original stock kernel exception for the exact
original seed25 offset2 decision. No original proof or certificate is edited.
The tactic uses the stock decide +kernel construction without its diagnostic
catch, and does not add an axiom or use native_decide.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace A325480Modular.AnchorCertificate.Offset2KernelDiagnosticL8f5

local instance : LookupSource :=
  ⟨Owner36Adaptive25G00.Owner36FullChecks.packedOracle,
   Owner36Adaptive25G00.Owner36FullChecks.allAuthentic⟩

open Lean Meta Elab Tactic

elab "offset2_kernel_unmasked_l8f5" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar || target.hasFVar then
    throwError "OFFSET2_DIAGNOSTIC: expected a closed original proposition"
  let proof ← mkDecideProof target
  logInfo "OFFSET2_DIAGNOSTIC: constructed stock decide proof; checking uncached kernel auxiliary"
  let auxName ← withOptions (Lean.Elab.async.set · false) do
    mkAuxLemma [] target proof (cache := false)
  logInfo "OFFSET2_DIAGNOSTIC: stock kernel accepted the exact original proposition"
  goal.assign (mkConst auxName)
  replaceMainGoal []

theorem offset2Decision : checkBlock 25 2 3 0x1dfdbedbffbedbedb7ff7f3a9ffffffffff7dbedf7ffffffffe97efffbedbeff6fb6fffdffffd4ffffffffefbffb6db7ffffffff49fdfffff7fb6fffdf7ffefffffba69fffffffedf7fffff7ffffffffe9527bf77fffffb7dbfdb7fbfeefffff3498a4a69299293fffd7fbedb6db6db6ffffe3d209 = true := by
  offset2_kernel_unmasked_l8f5

#print axioms offset2Decision

end A325480Modular.AnchorCertificate.Offset2KernelDiagnosticL8f5

import Lean.Elab.Tactic.BVDecide

/-! Kernel reduction of Lean's verified LRAT checker.
The SAT search and reflection setup follow Lean FRO's pinned
Lean.Meta.Tactic.BVDecide.Prover.Bitblast implementation, distributed
under Apache 2.0 and authored by Henrik Boving. -/

namespace W51.KernelBv
open Lean Lean.Meta Lean.Elab.Tactic
open Lean.Meta.Tactic.BVDecide
open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.Reflect

private def addData (name : Name) (value type : Expr) : CoreM Unit :=
  withOptions (fun options => options.set `compiler.extract_closed false) do
    addAndCompile <| .defnDecl {
      name := name
      levelParams := []
      type := type
      value := value
      hints := .abbrev
      safety := .safe
    }

private def kernelProver (context : TacticContext) : UnsatProver Unit :=
  fun _ reflected _ => do
    let circuit ← IO.lazyPure (fun _ => reflected.bvExpr.bitblast)
    let (renamed,_) := circuit.relabelNat'
    let clauses := AIG.toCNF renamed
    let answer ← runExternal clauses context.solver context.lratPath
      context.config.trimProofs context.config.timeout
      context.config.binaryProofs context.config.solverMode
    match answer with
    | .error _ => throwError "The finite Boolean statement has a counterexample."
    | .ok certificate =>
      addData context.exprDef reflected.expr (mkConst ``BVLogicalExpr)
      addData context.certDef (toExpr certificate) (mkConst ``String)
      let expression := mkConst context.exprDef
      let proofData := mkConst context.certDef
      let checked ← mkEqRefl (mkConst ``Bool.true)
      let proof := mkApp3 (mkConst ``unsat_of_verifyBVExpr_eq_true) expression proofData checked
      logInfo m!"Kernel LRAT reflection prepared."
      return .ok ⟨proof,()⟩

elab "kernel_bv" : tactic => do
  let config : Lean.Elab.Tactic.BVDecide.BVDecideConfig :=
    {timeout := 120, maxSteps := 2000000}
  IO.FS.withTempFile fun _ path => do
    let context ← TacticContext.new path config
    liftMetaFinishingTactic fun goal => do
      let normalized ← Normalize.bvNormalize goal config
      match normalized with
      | none => pure ()
      | some goal =>
        match ← closeWithBVReflection goal (kernelProver context) with
        | .ok _ => pure ()
        | .error _ => throwError "The finite Boolean statement could not be certified."

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_fourth (x : BitVec 8) (odd : x.getLsbD 0=true) :
    ((x*x)*(x*x) &&& 15#8)=1#8 := by
  kernel_bv

#print axioms odd_fourth
end W51.KernelBv

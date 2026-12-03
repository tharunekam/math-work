import Std.Tactic.BVDecide.LRAT.Checker
import Std.Data.HashMap.Lemmas
import Lean

namespace Green14LratProbe

private def cnf : Std.Sat.CNF Nat := ⟨#[[(0, true)], [(0, false)]]⟩

private def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addEmpty 3 #[1, 2]]

open Std.Tactic.BVDecide.LRAT

private theorem singletonClause {n : Nat} (p : Internal.PosFin n) (b : Bool) :
    Internal.DefaultClause.ofArray #[(p, b)] = some (Internal.DefaultClause.unit (p, b)) := by
  let m : Std.HashMap (Internal.PosFin n) Bool := .emptyWithCapacity 1
  have pair : m.getThenInsertIfNew? p b = (none, m.insertIfNew p b) := by
    apply Prod.ext <;> simp [m]
  have length : (m.insertIfNew p b).toList.length = 1 := by
    simp [m, Std.HashMap.length_toList, Std.HashMap.size_insertIfNew]
  have member : (p, b) ∈ (m.insertIfNew p b).toList := by
    apply Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
    rw [Std.HashMap.getElem?_insertIfNew] <;> simp [m]
  obtain ⟨q, eqList⟩ := List.length_eq_one_iff.mp length
  rw [eqList, List.mem_singleton] at member
  have contents : (m.insertIfNew p b).toList = [(p, b)] := by
    simpa only [member] using eqList
  have fold : #[(p, b)].foldl Internal.DefaultClause.ofArray.folder (some m) 0 1 =
      some (m.insertIfNew p b) := by
    change Internal.DefaultClause.ofArray.folder (some m) (p, b) = _
    simp [Internal.DefaultClause.ofArray.folder, pair]
  unfold Internal.DefaultClause.ofArray
  rw [show #[(p, b)].size = 1 from rfl]
  dsimp only [m] at fold
  rw [fold]
  exact congrArg some (Internal.DefaultClause.ext contents)

theorem contradictoryUnits : cnf.Unsat := by
  apply check_sound certificate cnf
  let p : Internal.PosFin 2 := ⟨1, by decide⟩
  have present : ∃ v, Std.Sat.CNF.VarMem v cnf :=
    ⟨0, [(0, true)], by simp [cnf], Or.inr (by simp)⟩
  have lifted : Internal.CNF.lift cnf = ⟨#[[(p, true)], [(p, false)]]⟩ := by
    unfold Internal.CNF.lift Std.Sat.CNF.relabelFin
    rw [dif_pos present]
    simp [Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel, cnf, p,
      Std.Sat.CNF.numLiterals, Std.Sat.CNF.maxLiteral, Std.Sat.CNF.Clause.maxLiteral,
      List.max?_toArray]
    constructor <;> first | rfl | (apply Prod.ext <;> first | rfl | (apply Subtype.ext; rfl))
  have converted : Internal.CNF.convertLRAT cnf =
      Internal.DefaultFormula.ofArray
        #[none, some (Internal.DefaultClause.unit (p, true)),
          some (Internal.DefaultClause.unit (p, false))] := by
    rw [Internal.CNF.convertLRAT, lifted]
    simp [Internal.CNF.convertLRAT', Internal.CNF.Clause.convertLRAT']
    have both := congr (congrArg
      (fun (a b : Option (Internal.DefaultClause 2)) => Internal.DefaultFormula.ofArray #[none, a, b])
      (singletonClause p true)) (singletonClause p false)
    exact both
  unfold check
  rw [converted]
  first
  | decide +kernel
  | decide_cbv
  | rw [Internal.compactLratChecker, Internal.compactLratChecker.go]
    decide +kernel

#print axioms singletonClause
#print axioms contradictoryUnits

end Green14LratProbe

import CubeSatAxes

/-! Kernel-reducible RUP checking and its soundness theorem. This module has
no embedded certificate and makes no cube-specific assertion. -/
namespace MathFleet.W58.CubeSat
open Std.Sat Std.Tactic.BVDecide

namespace KernelRup
open LRAT.Internal

private def checkedClause (c : CNF.Clause (PosFin n)) : Option (DefaultClause n) :=
  if h : c.Nodup ∧ (c.all fun l => !(c.contains (l.1, !l.2))) = true then
    let keys : ∀ i : PosFin n, (i, true) ∉ c ∨ (i, false) ∉ c := by
      intro i
      by_cases hi : (i, true) ∈ c
      · right
        have hn := List.all_eq_true.mp h.2 (i, true) hi
        simpa using hn
      · exact Or.inl hi
    some ⟨c, keys, h.1⟩
  else none

private theorem checkedClause_sat {v : PosFin n → Bool} {c : CNF.Clause (PosFin n)}
    {d : DefaultClause n} (hc : checkedClause c = some d)
    (hv : CNF.Clause.eval v c = true) : v ⊨ d := by
  have hd : d.clause = c := by
    unfold checkedClause at hc
    split at hc
    · cases hc
      rfl
    · cases hc
  change (c.any fun l => v l.1 == l.2) = true at hv
  obtain ⟨l, hl, he⟩ := List.any_eq_true.mp hv
  change (d.clause.any fun l => decide (v l.1 = l.2)) = true
  rw [hd]
  apply List.any_eq_true.mpr
  exact ⟨l, hl, by simpa using he⟩

private def action (n : Nat) : LRAT.IntAction →
    Option {a : DefaultClauseAction n // WellFormedAction a}
  | .addEmpty i hs => some ⟨.addEmpty i hs, trivial⟩
  | .del ids => some ⟨.del ids, trivial⟩
  | .addRup i ls hs => do
      let lits ← ls.toList.mapM (intToLiteral (n := n))
      let c ← checkedClause lits
      return ⟨.addRup i c hs, trivial⟩
  | .addRat .. => none

private def initial (f : CNF Nat) :=
  (CNF.lift f).clauses.toList.map checkedClause

private def proofActions (f : CNF Nat) (ops : Array LRAT.IntAction) :=
  ops.toList.filterMap (action (f.numLiterals + 1))

def check (ops : Array LRAT.IntAction) (f : CNF Nat) : Result :=
  lratChecker (DefaultFormula.ofArray (none :: initial f).toArray)
    ((proofActions f ops).map Subtype.val)

theorem sound (ops : Array LRAT.IntAction) (f : CNF Nat) (h : check ops f = .success) :
    f.Unsat := by
  have hw : ∀ a ∈ (proofActions f ops).map Subtype.val, WellFormedAction a := by
    intro a ha
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    exact w.property
  have hu := lratCheckerSound (DefaultFormula.ofArray (none :: initial f).toArray)
    (by apply DefaultFormula.readyForRupAdd_ofArray)
    (by apply DefaultFormula.readyForRatAdd_ofArray) _ hw h
  apply CNF.unsat_of_lift_unsat
  intro v
  apply eq_false_of_ne_true
  intro hv
  apply (unsat_of_cons_none_unsat _ hu) v
  simp only [Formula.formulaEntails_def, List.all_eq_true, decide_eq_true_eq]
  intro d hd
  have hd' : d ∈ (initial f).filterMap id := by
    simpa [Formula.toList, DefaultFormula.toList, DefaultFormula.ofArray] using hd
  obtain ⟨o, ho, hod⟩ := List.mem_filterMap.mp hd'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ho
  apply checkedClause_sat hod
  exact (Array.all_eq_true_iff_forall_mem (xs := (CNF.lift f).clauses)
    (p := fun c => CNF.Clause.eval v c)).mp hv c (by simpa using hc)

end KernelRup

#print axioms KernelRup.sound
end MathFleet.W58.CubeSat

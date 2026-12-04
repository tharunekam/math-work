import Rules
import Atoms
namespace W40Bridge

open W40Rules W40Dense W40Atoms W40Coloring

noncomputable def denseValue (h : Coloring) (i : Nat) : Bool :=
  W40Atoms.model (atomValue h) (forward i)

theorem dense_literal {a : Atom} (hs : forward (denseIndex a) = encode a) (h : Coloring) :
    denseValue h (denseIndex a) = atomValue h a := by
  rw [denseValue, hs, model_encode]

theorem dense_clause_sound {h : Coloring} {units : List W40Rules.Unit} {r : Rule}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (ha : admissible units r = true) :
    Std.Sat.CNF.Clause.eval (denseValue h) (denseClause r) = true := by
  obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨⟨a,b⟩, hm, he⟩ := List.any_eq_true.mp (clause_sound hp hn hu (of_decide_eq_true hv))
  apply List.any_eq_true.mpr
  refine ⟨(denseIndex a,b), List.mem_map.mpr ⟨(a,b),hm,rfl⟩, ?_⟩
  have hchecked := List.all_eq_true.mp hs (a,b) hm
  have ha : forward (denseIndex a) = encode a := eq_of_beq (Bool.and_eq_true_iff.mp hchecked).2
  change (denseValue h (denseIndex a) == b) = true
  rw [dense_literal ha]
  exact he

theorem denseCNF_sat {h : Coloring} {units : List W40Rules.Unit} (rules : List Rule)
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units) :
    Std.Sat.CNF.Sat (denseValue h) (denseCNF units rules) := by
  change ((rules.filter (admissible units)).map denseClause).toArray.all _ = true
  rw [List.all_toArray, List.all_eq_true]
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact dense_clause_sound hp hn hu (List.mem_filter.mp hr).2

end W40Bridge
namespace W40Cases

open W40Rules W40Bridge W40Coloring

theorem unitsFor_hold {h : Coloring} (first second : Bool)
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true)
    (ha : h 12 13 14 = first)
    (hb : (if first then h 10 11 12 else h 6 9 11) = second) :
    UnitsHold h (unitsFor first second) := by
  apply unitsHold_append (fixedUnits_hold h67 h78 hl hr)
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ha
  · cases first <;> exact hb

theorem outcome_of_case_unsat {first second : Bool}
    (closed : ∀ v, ¬ Std.Sat.CNF.Sat v (caseCNF first second)) (h : Coloring)
    (hp : Packet h)
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true)
    (ha : h 12 13 14 = first)
    (hb : (if first then h 10 11 12 else h 6 9 11) = second) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  exact closed (denseValue h)
    (denseCNF_sat _ hp hn (unitsFor_hold first second h67 h78 hl hr ha hb))

theorem outcome_of_cases_unsat (closed : ∀ first second v,
    ¬ Std.Sat.CNF.Sat v (caseCNF first second)) (h : Coloring)
    (hp : Packet h)
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) : Outcome h := by
  let first := h 12 13 14
  let second := if first then h 10 11 12 else h 6 9 11
  exact outcome_of_case_unsat (closed first second) h hp h67 h78 hl hr rfl rfl

end W40Cases
#print axioms W40Cases.outcome_of_cases_unsat

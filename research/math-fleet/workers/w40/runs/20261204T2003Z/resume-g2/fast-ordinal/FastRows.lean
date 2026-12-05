import FastUnrank
import ProbeRules

namespace W40FastRows
open W40Coloring W40Atoms W40Rules W40GuardedRows W40PairCheck W40MaskSolver W40Reflection

theorem row_order {r : Rule} (valid : r.Valid fixedUnits) :
    r.clause.all (fun l => ordered l.1) = true := by
  cases r with
  | packet a b c d slot bit =>
    obtain ⟨ab,bc,cd⟩ := valid
    unfold Rule.clause packetTriple
    dsimp only
    split <;> simp [color,ordered] <;> simp only [Fin.lt_def] at * <;> omega
  | unit a b c bit =>
    change ((a,b,c),bit) ∈ fixedUnits at valid
    simp only [fixedUnits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at valid
    rcases valid with h | h | h | h <;> obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := h <;> decide
  | _ =>
    simp only [Rule.Valid] at valid
    simp [Rule.clause,color,auxiliary,ordered] <;> simp only [Fin.lt_def] at * <;> omega

def read (i : Nat) : Nat :=
  match fromRecord (W40FastOrdinal.ruleAt true true i) with
  | none => 3
  | some r => if r.Valid fixedUnits then encode r.clause else 3

theorem candidate_models {h : Coloring} (pk : Packet h) (no : ¬ Outcome h)
    (units : UnitsHold h fixedUnits) (i : Nat) :
    Models (fun n => atomValue h (decode n)) (read i) := by
  unfold read
  split
  next => exact taut _
  next r _ =>
    split
    next valid =>
      obtain ⟨l,hl,modeled⟩ := List.any_eq_true.mp (clause_sound pk no units valid)
      refine ⟨address l,contains hl,(address_truth _ _).mpr ?_⟩
      change atomValue h (decode (index l.1)) = l.2
      rw [inverse (List.all_eq_true.mp (row_order valid) l hl)]
      exact eq_of_beq modeled
    next => exact taut _
end W40FastRows
#print axioms W40FastRows.candidate_models

namespace W40FastRows
open W40ProbeRules W40Coloring W40Atoms W40Rules W40GuardedRows W40PairCheck W40MaskSolver W40Reflection
theorem geometric {p q : Cube} {ops : List Operation}
    (closed : (evaluate read ops (seed (given p q))).isNone = true)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  have good := seeded h (given p q) (by
    intro l hl
    rcases List.mem_append.mp hl with a | b
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp a
      exact hp e he
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp b
      exact hq e he)
  have ok := eval_valid read (candidate_models pk no (fixedUnits_hold c1 c2 c3 c4)) ops _ good
  cases he : evaluate read ops (seed (given p q)) with
  | none => simp only [he,Invariant] at ok
  | some x => simp [he] at closed
end W40FastRows
#print axioms W40FastRows.geometric

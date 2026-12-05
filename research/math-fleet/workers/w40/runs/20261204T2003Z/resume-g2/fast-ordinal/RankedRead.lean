import FastRank
namespace W40RankedRead
open W40Coloring W40Atoms W40Rules W40GuardedRows W40PairCheck W40MaskSolver W40Reflection W40ProbeRules

def read (source : Nat → Nat) (i : Nat) : Nat :=
  match fromRecord (source i) with
  | none => 3
  | some r => if r.Valid fixedUnits then W40FastRank.encodeFast r.clause else 3

theorem modeled (source : Nat → Nat) {h : Coloring} (pk : Packet h) (no : ¬ Outcome h)
    (units : UnitsHold h fixedUnits) (i : Nat) :
    Models (fun n => atomValue h (decode n)) (read source i) := by
  unfold read
  split
  next => exact taut _
  next r _ =>
    split
    next valid =>
      have ordered := W40FastRows.row_order valid
      rw [W40FastRank.encode_eq _ ordered]
      obtain ⟨l,hl,htrue⟩ := List.any_eq_true.mp (clause_sound pk no units valid)
      refine ⟨address l,contains hl,(address_truth _ _).mpr ?_⟩
      change atomValue h (decode (index l.1)) = l.2
      rw [inverse (List.all_eq_true.mp ordered l hl)]
      exact eq_of_beq htrue
    next => exact taut _
end W40RankedRead
#print axioms W40RankedRead.modeled

namespace W40RankedRead
open W40ProbeRules W40Coloring W40Atoms W40Rules W40GuardedRows W40PairCheck W40MaskSolver W40Reflection
theorem geometric (source : Nat → Nat) {p q : Cube} {ops : List Operation}
    (closed : (evaluate (read source) ops (seed (given p q))).isNone = true)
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
  have ok := eval_valid (read source) (modeled source pk no (fixedUnits_hold c1 c2 c3 c4)) ops _ good
  cases he : evaluate (read source) ops (seed (given p q)) with
  | none => simp only [he,Invariant] at ok
  | some x => simp [he] at closed
end W40RankedRead
#print axioms W40RankedRead.geometric

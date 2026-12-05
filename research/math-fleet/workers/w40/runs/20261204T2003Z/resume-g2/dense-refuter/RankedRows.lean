import DenseInverse

namespace W40GuardedRows
open W40MaskSolver W40Rules W40Reflection W40Coloring W40Atoms W40PairCheck

def rankedRow (i : Nat) :=
  match row i with
  | none => 3
  | some ls => if ls.all (fun l => ordered l.1) then encode ls else 3

theorem ranked_models {h : Coloring} (pk : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (i : Nat) :
    Models (fun n => atomValue h (decode n)) (rankedRow i) := by
  unfold rankedRow
  cases hr : row i with
  | none => exact taut _
  | some ls =>
    change Models _ (if ls.all (fun l => ordered l.1) then encode ls else 3)
    split
    next orderedAll =>
      have ok : ls.all (fun l => decide (decode (index l.1)=l.1)) = true :=
        List.all_eq_true.mpr fun l hl => decide_eq_true (inverse (List.all_eq_true.mp orderedAll l hl))
      simpa only [readRow,hr,ok,if_true] using row_valid pk hn hu i
    next => exact taut _

def checkedRows (rs : List Nat) (p q : Cube) (t : W40ProgramSearch.Plan) :=
  solve rs (seed (given p q)) (plan t)

theorem target_rows {p q : Cube} {rs : List Nat} {t : W40ProgramSearch.Plan}
    (check : checkedRows rs p q t = true) {h : Coloring}
    (modeled : Packet h → ¬ Outcome h → UnitsHold h fixedUnits →
      ∀ r ∈ rs, Models (fun n => atomValue h (decode n)) r)
    (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  apply impossible _ (modeled pk no (fixedUnits_hold c1 c2 c3 c4)) _ _ _ check
  apply seeded
  intro l hl
  rcases List.mem_append.mp hl with p | q
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp p
    exact hp e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp q
    exact hq e he

end W40GuardedRows
#print axioms W40GuardedRows.target_rows
#print axioms W40GuardedRows.ranked_models

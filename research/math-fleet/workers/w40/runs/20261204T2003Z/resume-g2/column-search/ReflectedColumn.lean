import CompileIndex
import RankedRows

namespace W40ReflectedColumn
open W40ColumnSolver W40GuardedRows W40Rules W40Reflection W40Coloring W40Atoms W40PairCheck

def clues (p q : Cube) := (given p q).map fun l => W40MaskSolver.flip (address l)

def accepts (p q : Cube) (ids : List Nat) (t : W40ProgramSearch.Plan) :=
  let g := compile (ids.map rankedRow)
  search g (initial g (seed (given p q)) (clues p q)) (plan t)

theorem target {p q : Cube} {ids : List Nat} {t : W40ProgramSearch.Plan}
    (ok : accepts p q ids t = true) {h : Coloring}
    (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  apply W40ColumnSolver.impossible (v := fun i => atomValue h (decode i)) _ _ _ _ _ ok
  · apply compiled_models _ (taut _)
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact ranked_models pk no (fixedUnits_hold c1 c2 c3 c4) i
  · rw [start_good]
    apply seeded
    intro l hl
    rcases List.mem_append.mp hl with p | q
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp p
      exact hp e he
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp q
      exact hq e he

end W40ReflectedColumn
#print axioms W40ReflectedColumn.target

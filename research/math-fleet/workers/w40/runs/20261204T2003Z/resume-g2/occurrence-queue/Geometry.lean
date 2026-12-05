import DenseTree
import GuardedRows

namespace W40DenseTreeGeometry
open W40GuardedRows W40Rules W40Reflection W40Coloring W40PairCheck
def checked (p q : Cube) (ids : List Nat) (t : W40ProgramSearch.Plan) :=
  W40DenseTree.solve (ids.map readRow) (seed (given p q)) (plan t)

theorem target {p q : Cube} {ids : List Nat} {t : W40ProgramSearch.Plan}
    (ok : checked p q ids t = true) {h : Coloring}
    (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro missing
  apply W40DenseTree.impossible (v := fun i => atomValue h (decode i)) _ _ _ _ _ ok
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact row_valid pk missing (fixedUnits_hold c1 c2 c3 c4) i
  · apply seeded
    intro l hl
    rcases List.mem_append.mp hl with p | q
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp p
      exact hp e he
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp q
      exact hq e he
end W40DenseTreeGeometry
#print axioms W40DenseTreeGeometry.target

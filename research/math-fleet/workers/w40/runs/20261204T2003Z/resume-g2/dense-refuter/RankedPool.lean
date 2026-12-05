import RankedRows
import DenseTree

namespace W40RankedPool
open W40MaskSolver W40GuardedRows W40Rules W40Reflection W40Coloring W40Atoms W40PairCheck

abbrev Pool := {rs : List Nat // ∀ (h : Coloring), Packet h → ¬ Outcome h → UnitsHold h fixedUnits →
  ∀ r ∈ rs, Models (fun n => atomValue h (decode n)) r}

def certify (ids ms : List Nat) (eq : ids.map rankedRow = ms) : Pool := by
  refine ⟨ms,?_⟩
  intro h pk hn hu r hr
  rw [← eq] at hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact ranked_models pk hn hu i

def together (ps : List Pool) : Pool := by
  refine ⟨ps.flatMap Subtype.val,?_⟩
  intro h hp hn hu r hr
  obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hr
  exact p.property h hp hn hu _ hm

def checked (ps : Pool) (p q : Cube) (tree : W40ProgramSearch.Plan) :=
  W40DenseTree.solve ps.val (seed (given p q)) (plan tree)

theorem target (ps : Pool) {p q : Cube} {tree : W40ProgramSearch.Plan} {h : Coloring}
    (ok : checked ps p q tree = true) (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  apply W40DenseTree.impossible _ (ps.property h pk no (fixedUnits_hold c1 c2 c3 c4)) _ _ _ ok
  apply seeded
  intro l hl
  rcases List.mem_append.mp hl with p | q
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp p
    exact hp e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp q
    exact hq e he

end W40RankedPool
#print axioms W40RankedPool.target

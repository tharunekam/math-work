import SeedPlacement
import Seed2139

/-! The registered positive list realization supplies every edge of the initial marked board. -/
namespace W402.Seeded.Diagram2139
open W402.GrowthProgram W402.ConcreteMemo
open SimpleGraph

private theorem edge_coverage : ∀ i j : Fin 22, adjacent root i.val j.val = true →
    i.val < root.size ∧ j.val < root.size ∧
      ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges) := by
  decide +kernel

private theorem root_stable : Stable root := by
  have symmetric : ∀ i j : Fin 22, adjacent root i.val j.val = true →
      adjacent root j.val i.val = true := by decide +kernel
  exact ⟨by decide, fun i j hi hj edge => symmetric ⟨i, hi⟩ ⟨j, hj⟩ edge⟩

theorem excludes {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (xs : List V) (length : xs.length = 13) (distinct : xs.Nodup)
    (marks : xs.take 2 = [a, b])
    (positive : ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) : False := by
  exact W402.OrientedMemo.check_impossible world apart (fun _ => false) includeLong pivotWord noReference
    11 root 1434 4164 root_stable checked
    (W402.Seeded.placement_of_list root edges (by decide) (by decide)
      edge_coverage xs length distinct marks positive)

end W402.Seeded.Diagram2139

#print axioms W402.Seeded.Diagram2139.excludes

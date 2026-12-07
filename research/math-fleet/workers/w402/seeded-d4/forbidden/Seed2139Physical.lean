import SeedPlacement
import NegativePlacement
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
    (missing : ¬ W402.Seeded.Negative2467.Occurs G a b)
    (xs : List V) (length : xs.length = 13) (distinct : xs.Nodup)
    (marks : xs.take 2 = [a, b])
    (positive : ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) : False := by
  let real (board : Board) := Nonempty (Placement G.Adj a b board)
  have rejected (board : Board) (positiveTest : W402.Seeded.Negative2467.contains board = true)
      (actual : real board) : False := by
    obtain ⟨placement⟩ := actual
    exact missing (W402.Seeded.Negative2467.occurs_of_contains placement positiveTest)
  have copied (old next : Board) (image : Nat → Nat) (success : base.embeds old next image = true) :
      real next → real old := by
    change false = true at success
    cases success
  have noPlacement := base.check_closeWhen W402.Seeded.Negative2467.contains real Stable rejected
    (W402.OrientedMemo.decode_preserved includeLong pivotWord noReference)
    (W402.OrientedMemo.decode_covered includeLong world apart pivotWord noReference) copied
    10 root 803 2381 root_stable checked
  exact noPlacement (W402.Seeded.placement_of_list root edges (by decide) (by decide)
    edge_coverage xs length distinct marks positive)

end W402.Seeded.Diagram2139

#print axioms W402.Seeded.Diagram2139.excludes

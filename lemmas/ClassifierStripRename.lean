import ClassifierStripNode

/-! # Transport of both colors and the binary bound.
Session sess-20261210-0059-a615. -/
namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.GlobalRoot Cage70.MaxRoot

abbrev Perms := Bool → Equiv.Perm V
def renamed (R : Inc) (p : Perms) := relabel R (p false) (p true)
def renamedNode (p : Perms) (x : Node) : Node := (x.1, p x.1 x.2)

theorem renamed_side (R : Inc) (p : Perms) (s : Bool) :
    side (renamed R p) s = relabel (side R s) (p s) (p (!s)) := by
  cases s <;> rfl

theorem renamed_distant (R : Inc) (p : Perms) (s : Bool) (x y : V) :
    distant (side (renamed R p) s) x y ↔ distant (side R s) (p s x) (p s y) := by
  rw [renamed_side]
  exact distant_relabel _ _ _ _ _

theorem renamed_binary {R : Inc} (p : Perms)
    (h : ∀ s (x z : V), (Balance.P (side R s) x z).card ≤ 1)
    (s : Bool) (x z : V) : (Balance.P (side (renamed R p) s) x z).card ≤ 1 := by
  change pointCount (side (renamed R p) s) x z ≤ 1
  rw [renamed_side,pointCount_relabel]
  exact h _ _ _

theorem renamed_adj {R : Inc} {p : Perms} {x y : Node}
    (e : Adj R (renamedNode p x) (renamedNode p y)) : Adj (renamed R p) x y := by
  have flip : ∀ i j : Bool, i ≠ j → (!i) = j := by decide
  refine ⟨e.1,?_⟩
  rw [renamed_side]
  change side R x.1 (p x.1 x.2) (p (!x.1) y.2) = true
  rw [flip _ _ (show x.1 ≠ y.1 from e.1)]
  exact e.2

theorem renamed_far {R : Inc} {p : Perms} {x y : Node}
    (e : Far R (renamedNode p x) (renamedNode p y)) : Far (renamed R p) x y := by
  refine ⟨e.1,(renamed_distant _ _ _ _ _).mpr ?_⟩
  have e' := e.2
  change distant (side R x.1) (p x.1 x.2) (p y.1 y.2) at e'
  rw [← (show x.1 = y.1 from e.1)] at e'
  exact e'

end Cage70.PerfectStrip
#print axioms Cage70.PerfectStrip.renamed_binary
#print axioms Cage70.PerfectStrip.renamed_adj
#print axioms Cage70.PerfectStrip.renamed_far

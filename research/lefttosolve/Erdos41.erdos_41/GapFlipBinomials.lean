module
prelude
public import GapSumsetCorrection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Erdos41.GapFlipBinomials
open ListTripleBridge ExactGapCounting GapSumsetCorrection

/-- The selected positive differences leaving a given origin and ending at an anchor. -/
def upperAt (T G : Finset Nat) (z : Nat → Nat) (u : Nat) : Finset Nat :=
  G.filter fun d => z d=u ∧ z d+d∈T

theorem flip_sum (T G : Finset Nat) (z : Nat → Nat) :
    (flips T G z).card = ∑ u ∈ G.image z, ((upperAt T G z u).card).choose 2 := by
  classical
  have lands : Set.MapsTo (fun p : Nat × Nat => z p.1) (flips T G z) (G.image z) := by
    intro p hp
    have m := (Finset.mem_filter.mp hp).1
    exact Finset.mem_image_of_mem z (Finset.mem_product.mp m).1
  rw [Finset.card_eq_sum_card_fiberwise lands]
  apply Finset.sum_congr rfl
  intro u _
  let S := upperAt T G z u
  have eq : ((flips T G z).filter (fun p => z p.1=u)) =
      ((S ×ˢ S).filter (fun p => p.1<p.2)) := by
    ext ⟨d,e⟩
    simp only [flips,S,upperAt,Finset.mem_filter,Finset.mem_product]
    grind
  rw [eq, Finset.card_product_filter_lt]

/-- The complete anchored gap sumset correction with the binomial multiplicity at each origin. -/
theorem identity (P : Nat → Prop) (b3 : Unique P) (T G : Finset Nat) (z : Nat → Nat)
    (old : ∀ x ∈ T, P x) (edges : ∀ d ∈ G, 0<d ∧ P (z d) ∧ P (z d+d)) :
    T.card*G.card = (outside P T G).card +
      (∑ u ∈ G.image z, ((upperAt T G z u).card).choose 2) + (cancelled T G z).card := by
  rw [← flip_sum]
  exact GapSumsetCorrection.count P b3 T G z old edges

end Erdos41.GapFlipBinomials
#print axioms Erdos41.GapFlipBinomials.flip_sum
#print axioms Erdos41.GapFlipBinomials.identity

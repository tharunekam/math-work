import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace W121.NeighborhoodSampling

/-- Number of uniform q-subsets of D that miss a prescribed set B. -/
theorem avoiding_subsets {V : Type*} [DecidableEq V] (D B : Finset V) (q : ℕ) :
    ((D.powersetCard q).filter (fun S => Disjoint S B)).card =
      (D \ B).card.choose q := by
  classical
  have set_eq : (D.powersetCard q).filter (fun S => Disjoint S B) =
      (D \ B).powersetCard q := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hD, hcard⟩, hB⟩
      exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hD hx, fun hxB =>
        Finset.disjoint_left.mp hB hx hxB⟩, hcard⟩
    · rintro ⟨h, hcard⟩
      refine ⟨⟨fun x hx => (Finset.mem_sdiff.mp (h hx)).1, hcard⟩, ?_⟩
      exact Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp (h hx)).2)
  rw [set_eq, Finset.card_powersetCard]

/-- Sum a supporting-line estimate over the sampled subsets. At the
aggregate mean degree d, the sum of the linear correction is zero. -/
theorem aggregate_support {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι)
    (x y score : ι → K) (d f m : K)
    (hmean : ∑ i ∈ s, y i = d * ∑ i ∈ s, x i)
    (hsupport : ∀ i ∈ s, x i * f + m * (y i - d * x i) ≤ score i) :
    (∑ i ∈ s, x i) * f ≤ ∑ i ∈ s, score i := by
  have hsum := Finset.sum_le_sum hsupport
  simpa only [Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hmean, sub_self, mul_zero, add_zero] using hsum

end W121.NeighborhoodSampling

#print axioms W121.NeighborhoodSampling.avoiding_subsets
#print axioms W121.NeighborhoodSampling.aggregate_support

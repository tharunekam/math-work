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

/-- Total surviving items over all q-subsets, allowing a different set
of blocking vertices for each item. Instantiate items with vertices or edges. -/
theorem total_survivors {V ι : Type*} [DecidableEq V]
    (D : Finset V) (items : Finset ι) (bad : ι → Finset V) (q : ℕ) :
    ∑ S ∈ D.powersetCard q, (items.filter (fun i => Disjoint S (bad i))).card =
      ∑ i ∈ items, (D \ bad i).card.choose q := by
  classical
  calc
    _ = ∑ S ∈ D.powersetCard q, ∑ i ∈ items,
        if Disjoint S (bad i) then (1 : ℕ) else 0 := by simp
    _ = ∑ i ∈ items, ∑ S ∈ D.powersetCard q,
        if Disjoint S (bad i) then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simpa using avoiding_subsets D (bad i) q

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

#print axioms W121.NeighborhoodSampling.total_survivors
#print axioms W121.NeighborhoodSampling.avoiding_subsets
#print axioms W121.NeighborhoodSampling.aggregate_support

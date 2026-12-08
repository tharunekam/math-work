import Mathlib

namespace MO364725.Resume.RankTwelveStars

theorem punctured_bezout {K C : Type*} [CommRing K] [Fintype C]
    (r a w : C → K) (j : C) (u : K) (hu : u * r j = 1)
    (hrel : ∑ k, r k * a k = 0) (hbez : ∑ k, w k * a k = 1) :
    ∃ w' : C → K, w' j = 0 ∧ ∑ k, w' k * a k = 1 := by
  refine ⟨fun k => w k - w j * u * r k, ?_, ?_⟩
  · rw [mul_assoc, hu, mul_one, sub_self]
  · calc
      (∑ k, (w k - w j * u * r k) * a k) =
          (∑ k, w k * a k) - (w j * u) * ∑ k, r k * a k := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      _ = 1 := by rw [hbez, hrel, mul_zero, sub_zero]

theorem restricted_relation {K R C : Type*} [CommRing K] [Fintype C]
    [DecidableEq C] (A : R → C → K) (a : C → K) (r : R) (j : C)
    (hrel : ∀ i, ∑ k, A i k * a k = 0)
    (hj : ∀ i, i ≠ r → A i j = 0) (i : R) (hi : i ≠ r) :
    (Finset.univ.erase j).sum (fun k => A i k * a k) = 0 := by
  calc
    _ = ∑ k, A i k * a k := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro k _ hnot
      have he : k = j := by
        by_contra hn
        exact hnot (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ k⟩)
      subst k
      simp [hj i hi]
    _ = 0 := hrel i

theorem row_card_lt_of_two_hits {R C : Type*} [Fintype R] [DecidableEq C]
    (S : R → Finset C) (r : R)
    (two : ∀ j ∈ S r, ∃ i, i ≠ r ∧ j ∈ S i)
    (pair : ∀ i, i ≠ r → ∀ j ∈ S r, ∀ k ∈ S r,
      j ∈ S i → k ∈ S i → j = k) :
    (S r).card < Fintype.card R := by
  classical
  let f : S r → R := fun j => Classical.choose (two j j.property)
  have hf : ∀ j : S r, f j ≠ r ∧ (j : C) ∈ S (f j) :=
    fun j => Classical.choose_spec (two j j.property)
  have hinj : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    exact pair (f j) (hf j).1 j j.property k k.property (hf j).2
      (he.symm ▸ (hf k).2)
  have hn : ¬ Function.Surjective f := by
    intro h
    obtain ⟨j, hj⟩ := h r
    exact (hf j).1 hj
  simpa using Fintype.card_lt_of_injective_not_surjective f hinj hn

theorem two_rows_intersect_exactly_at_column {R C : Type*} [DecidableEq C]
    (S : R → Finset C) (r s : R) (j : C) (hj : j ∈ S r) (hk : j ∈ S s)
    (pair : ∀ k, k ∈ S r → k ∈ S s → k = j) :
    S r ∩ S s = {j} := by
  ext k
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact pair k h1 h2
  · rintro rfl
    exact ⟨hj, hk⟩

end MO364725.Resume.RankTwelveStars

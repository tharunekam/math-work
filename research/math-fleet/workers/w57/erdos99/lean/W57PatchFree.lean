import W57Patch

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.Patch

/-- Once H hits every diameter pair of an optimal packing, fewer than
|H| freely insertable separated sites can remain in the strict diameter lens. -/
theorem free_insertion_capacity {A H Q : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun T : Finset ℝ² => diam (T : Set ℝ²))
      {T : Finset ℝ² | T.card = A.card ∧ Erdos99.HasMinDist1 T} A)
    (hH : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hQQ : ∀ p ∈ Q, ∀ q ∈ Q, dist p q < diam (A : Set ℝ²))
    (hSQ : ∀ p ∈ A \ H, ∀ q ∈ Q, dist p q < diam (A : Set ℝ²))
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 1 ≤ dist p q)
    (hfree : ∀ p ∈ A \ H, ∀ q ∈ Q, 1 ≤ dist p q) :
    Q.card < H.card := by
  classical
  have hSS (p : ℝ²) (hp : p ∈ A \ H) (q : ℝ²) (hq : q ∈ A \ H) :
      dist p q < diam (A : Set ℝ²) := by
    obtain ⟨hpA, hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hqA, hqH⟩ := Finset.mem_sdiff.mp hq
    apply lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA)
    intro he
    exact (hcover p hpA q hqA he).elim hpH hqH
  have hret : retained (A \ H) Q = A \ H := by
    ext p
    change (p ∈ (A \ H).filter (fun x => ∀ q ∈ Q, 1 ≤ dist x q)) ↔ _
    exact ⟨fun hp => (Finset.mem_filter.mp hp).1,
      fun hp => Finset.mem_filter.mpr ⟨hp, hfree p hp⟩⟩
  have h := exchange_capacity (S := A \ H) (Q := Q) hA hmin Finset.sdiff_subset
    hSS hQQ hSQ hsep
  rw [hret] at h
  have hcard := Finset.card_sdiff_add_card_eq_card hH
  omega

/-- For a singleton diameter cover, every prospective site in the strict
diameter lens is at distance strictly below one from a surviving site. -/
theorem singleton_cover_excludes_holes {A H : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun T : Finset ℝ² => diam (T : Set ℝ²))
      {T : Finset ℝ² | T.card = A.card ∧ Erdos99.HasMinDist1 T} A)
    (hH : H ⊆ A) (hcard : H.card = 1)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (x : ℝ²) (hlens : ∀ p ∈ A \ H, dist p x < diam (A : Set ℝ²)) :
    ∃ p ∈ A \ H, dist p x < 1 := by
  classical
  by_contra! hfree
  obtain ⟨a, ha, b, hb, hab⟩ := hA.2
  have hle : dist a b ≤ diam (A : Set ℝ²) :=
    dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
  have hpos : 0 < diam (A : Set ℝ²) := by linarith
  have h := free_insertion_capacity (Q := {x}) hA hmin hH hcover
    (by simpa using hpos)
    (by simpa using hlens)
    (by simp)
    (by simpa using hfree)
  simpa [hcard] using h

end W57.Patch

#print axioms W57.Patch.free_insertion_capacity
#print axioms W57.Patch.singleton_cover_excludes_holes

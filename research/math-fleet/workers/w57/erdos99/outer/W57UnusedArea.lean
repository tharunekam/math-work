import W57PocketExchange

open Set Metric EuclideanGeometry EstablishedExternalResults
open scoped Classical BigOperators

namespace W57.UnusedArea

/-- Any simultaneous filling inside a diameter-preserving container must use fewer
sites than were removed when a cover of all old diameter pairs was deleted. -/
theorem finite_filling_lt_cover {A H X : Finset ℝ²} {K : Set ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hAK : (A : Set ℝ²) ⊆ K)
    (hK : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ diam (A : Set ℝ²))
    (hXK : (X : Set ℝ²) ⊆ interior K)
    (hX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q)
    (hSX : ∀ p ∈ A \ H, ∀ q ∈ X, 1 ≤ dist p q) : X.card < H.card := by
  classical
  let D := diam (A : Set ℝ²)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (E99.ContactMinimal.one_le_diam hA)
  have hstrict {x y : ℝ²} (hx : x ∈ interior K) (hy : y ∈ K) : dist x y < D := by
    have hball : K ⊆ closedBall y D := fun z hz => mem_closedBall.mpr (hK z hz y hy)
    have h := interior_mono hball hx
    rwa [interior_closedBall y hD.ne',mem_ball] at h
  let S := A \ H
  let P (_ : Fin 1) := X
  have old (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hne : p ≠ q) :
      1 ≤ dist p q ∧ dist p q < D := by
    obtain ⟨hpA,hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hqA,hqH⟩ := Finset.mem_sdiff.mp hq
    exact ⟨hA.1 p hpA q hqA hne,lt_of_le_of_ne (hK p (hAK hpA) q (hAK hqA))
      (fun h => (hcover p hpA q hqA h).elim hpH hqH)⟩
  have pockets : W57.PocketExchange.PocketBounds S P D := by
    constructor
    · intro _ p hp q hq hne
      exact ⟨hX p hp q hq hne,hstrict (hXK hp) (interior_subset (hXK hq))⟩
    · intro i j hne; exact (hne (Subsingleton.elim i j)).elim
    · intro p hp _ q hq
      exact ⟨hSX p hp q hq,dist_comm q p ▸ hstrict (hXK hq) (hAK (Finset.mem_sdiff.mp hp).1)⟩
  by_contra! h
  have hc : A.card ≤ S.card + ∑ i, (P i).card := by
    have hs : (∑ i, (P i).card) = X.card := by simp [P]
    change A.card ≤ (A \ H).card + _
    rw [Finset.card_sdiff_of_subset hHA,hs]
    have hle := Finset.card_le_card hHA
    omega
  obtain ⟨o,ho,_⟩ := hA.2
  obtain ⟨B,hcard,hsep,hdiam⟩ := W57.PocketExchange.exists_exact_trial hD
    (Finset.card_pos.mpr ⟨o,ho⟩) hc old pockets
  exact hdiam.ne (E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hmin hcard hsep hdiam.le).2

/-- Specialization to the original convex hull. Clearance from the deleted
diameter-cover sites is unnecessary. -/
theorem convexHull_filling_lt_cover {A H X : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hXK : (X : Set ℝ²) ⊆ interior (convexHull ℝ (A : Set ℝ²)))
    (hX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q)
    (hSX : ∀ p ∈ A \ H, ∀ q ∈ X, 1 ≤ dist p q) : X.card < H.card := by
  apply finite_filling_lt_cover hA hmin hHA hcover (subset_convexHull ℝ _) _ hXK hX hSX
  intro p hp q hq
  have hb : Bornology.IsBounded (A : Set ℝ²) := A.finite_toSet.isBounded
  have h := dist_le_diam_of_mem (isBounded_convexHull.2 hb) hp hq
  rwa [convexHull_diam] at h

#print axioms finite_filling_lt_cover
#print axioms convexHull_filling_lt_cover

end W57.UnusedArea

import SkeletonChain.SkeletonEHyp

/-! Exact-cardinality exchanges for the planar diameter minimization in Erdős 99. -/

open Set Metric EuclideanGeometry EstablishedExternalResults
open scoped Classical BigOperators

namespace W57.PocketExchange

/-- Finite fillings of open pockets need only be checked for these pairwise constraints.
The retained fixed sites are checked separately, after deleting a diameter cover. -/
structure PocketBounds {k : ℕ} (S : Finset ℝ²) (X : Fin k → Finset ℝ²) (D : ℝ) : Prop where
  inside : ∀ i, ∀ p ∈ X i, ∀ q ∈ X i, p ≠ q → 1 ≤ dist p q ∧ dist p q < D
  across : ∀ i j, i ≠ j → ∀ p ∈ X i, ∀ q ∈ X j, 1 ≤ dist p q ∧ dist p q < D
  fixedTo : ∀ p ∈ S, ∀ i, ∀ q ∈ X i, 1 ≤ dist p q ∧ dist p q < D

/-- Select exactly n sites from the disjoint union of the surviving fixed sites and
the finite pocket fillings. A unit-distance pair need not survive this selection. -/
theorem exists_exact_trial {k n : ℕ} {S : Finset ℝ²} {X : Fin k → Finset ℝ²} {D : ℝ}
    (hD : 0 < D) (hn : 0 < n)
    (hsize : n ≤ S.card + ∑ i, (X i).card)
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q ∧ dist p q < D)
    (hX : PocketBounds S X D) :
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D := by
  classical
  let U := Finset.univ.biUnion X
  have hU (p : ℝ²) (hp : p ∈ U) : ∃ i, p ∈ X i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i,hi⟩
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint X := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have h := (hX.across i j hij p hpi p hpj).1
    rw [dist_self] at h
    linarith
  have hcardU : U.card = ∑ i, (X i).card := Finset.card_biUnion hdisj
  have hsU (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ U) :
      1 ≤ dist p q ∧ dist p q < D := by
    obtain ⟨i,hi⟩ := hU q hq
    exact hX.fixedTo p hp i q hi
  have hd : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro p hp hpU
    have h := (hsU p hp p hpU).1
    rw [dist_self] at h
    linarith
  have hcap : n ≤ (S ∪ U).card := by
    rwa [Finset.card_union_of_disjoint hd,hcardU]
  have hpair (p : ℝ²) (hp : p ∈ S ∪ U) (q : ℝ²) (hq : q ∈ S ∪ U) (hne : p ≠ q) :
      1 ≤ dist p q ∧ dist p q < D := by
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact hS p hp q hq hne
    · exact hsU p hp q hq
    · simpa only [dist_comm q p] using hsU q hq p hp
    · obtain ⟨i,hi⟩ := hU p hp
      obtain ⟨j,hj⟩ := hU q hq
      by_cases hij : i = j
      · subst j
        exact hX.inside i p hi q hj hne
      · exact hX.across i j hij p hi q hj
  obtain ⟨B,hsub,hcard⟩ := Finset.exists_subset_card_eq hcap
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,q,hq,hdiam⟩ := E99.Skeleton.exists_dist_eq_diam hB
  refine ⟨B,hcard,fun x hx y hy hne => (hpair x (hsub hx) y (hsub hy) hne).1,?_⟩
  rw [← hdiam]
  by_cases he : p = q
  · simpa only [he,dist_self] using hD
  · exact (hpair p (hsub hp) q (hsub hq) he).2

/-- In any canonical optimizer, the total pocket occupancy is less than one site per
original mobile label plus the size of any cover of the fixed diameter pairs. -/
theorem capacity_lt_labels_add_cover {k : ℕ} {A S H : Finset ℝ²} {X : Fin k → Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hSA : S ⊆ A) (hHS : H ⊆ S) (hcard : A.card = S.card + k)
    (hcover : ∀ p ∈ S, ∀ q ∈ S, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hX : PocketBounds (S \ H) X (diam (A : Set ℝ²))) :
    ∑ i, (X i).card < k + H.card := by
  classical
  have hD := lt_of_lt_of_le zero_lt_one (E99.ContactMinimal.one_le_diam hA)
  obtain ⟨p,hp,_,_,_⟩ := hA.2
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨p,hp⟩
  have hS (x : ℝ²) (hx : x ∈ S \ H) (y : ℝ²) (hy : y ∈ S \ H) (hne : x ≠ y) :
      1 ≤ dist x y ∧ dist x y < diam (A : Set ℝ²) := by
    obtain ⟨hxS,hxH⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyS,hyH⟩ := Finset.mem_sdiff.mp hy
    refine ⟨hA.1 x (hSA hxS) y (hSA hyS) hne,
      lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded (hSA hxS) (hSA hyS)) ?_⟩
    exact fun he => (hcover x hxS y hyS he).elim hxH hyH
  by_contra! hbad
  have hbound : A.card ≤ (S \ H).card + ∑ i, (X i).card := by
    rw [Finset.card_sdiff_of_subset hHS,hcard]
    have hle := Finset.card_le_card hHS
    omega
  obtain ⟨B,hBcard,hsep,hd⟩ := exists_exact_trial hD hpos hbound hS hX
  exact hd.ne (E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hmin hBcard hsep hd.le).2

/-- A positive distance from an interior point cannot attain a uniform upper bound
for all points of its open neighborhood. -/
private theorem dist_lt_of_open_bound {U : Set ℝ²} {p q : ℝ²} {D : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hdist : 1 ≤ dist p q)
    (hbound : ∀ x ∈ U, dist x q ≤ D) : dist p q < D := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU p hp
  let d := dist p q
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one hdist
  let t := (r / 2) / d
  have ht : 0 < t := div_pos (half_pos hr) hd
  have htd : t * d = r / 2 := div_mul_cancel₀ _ hd.ne'
  have hnorm : ‖p - q‖ = d := (dist_eq_norm p q).symm
  let w := p + t • (p - q)
  have hwp : w - p = t • (p - q) := by dsimp [w]; abel
  have hwq : w - q = (1 + t) • (p - q) := by
    dsimp [w]
    rw [add_smul,one_smul]
    abel
  have hclose : dist w p < r := by
    rw [dist_eq_norm,hwp,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hnorm,htd]
    linarith
  have hfar : dist w q = d + r / 2 := by
    rw [dist_eq_norm,hwq,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t),
      hnorm,add_mul,one_mul,htd]
  have h := hbound w (hball (Metric.mem_ball.mpr hclose))
  rw [hfar] at h
  change d < D
  linarith

/-- Distances supplied only weakly by independent open pockets are strictly below D
for all finite choices across distinct pockets or between a pocket and the fixed set. -/
theorem pocketBounds_of_open {k : ℕ} {S : Finset ℝ²} {X : Fin k → Finset ℝ²}
    (U : Fin k → Set ℝ²) {D : ℝ} (hopen : ∀ i, IsOpen (U i))
    (hmem : ∀ i, (X i : Set ℝ²) ⊆ U i)
    (hinside : ∀ i, ∀ p ∈ X i, ∀ q ∈ X i, p ≠ q → 1 ≤ dist p q ∧ dist p q < D)
    (hacross : ∀ i j, i ≠ j → ∀ p ∈ U i, ∀ q ∈ U j, 1 ≤ dist p q ∧ dist p q ≤ D)
    (hfixed : ∀ p ∈ S, ∀ i, ∀ q ∈ U i, 1 ≤ dist p q ∧ dist p q ≤ D) :
    PocketBounds S X D := by
  refine ⟨hinside,?_,?_⟩
  · intro i j hij p hp q hq
    have hi := hmem i hp
    have hj := hmem j hq
    have hl := (hacross i j hij p hi q hj).1
    exact ⟨hl,dist_lt_of_open_bound (hopen i) hi hl
      (fun x hx => (hacross i j hij x hx q hj).2)⟩
  · intro p hp i q hq
    have hi := hmem i hq
    have h (x : ℝ²) (hx : x ∈ U i) : 1 ≤ dist x p ∧ dist x p ≤ D := by
      simpa only [dist_comm x p] using hfixed p hp i x hx
    refine ⟨(hfixed p hp i q hi).1,?_⟩
    simpa only [dist_comm q p] using
      dist_lt_of_open_bound (hopen i) hi (h q hi).1 (fun x hx => (h x hx).2)

#print axioms pocketBounds_of_open
#print axioms exists_exact_trial
#print axioms capacity_lt_labels_add_cover

end W57.PocketExchange

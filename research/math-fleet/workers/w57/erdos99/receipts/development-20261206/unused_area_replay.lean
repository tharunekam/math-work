import Mathlib
/- Diagnostic with canonical expanded point binders and original upstream helper proofs. -/
open Set Metric EuclideanGeometry Filter
open scoped Classical Real BigOperators
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace Erdos99
def HasMinDist1 (A : Finset ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
end Erdos99
namespace E99.ContactMinimal
lemma one_le_diam {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A) :
    1 ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.2
  have h := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  linarith
lemma minimizer_of_sep_of_diam_le {A B : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A)
    (hcard : B.card = A.card)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hdiam : diam (B : Set ℝ²) ≤ diam (A : Set ℝ²)) :
    Erdos99.HasMinDist1 B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) := by
  have hD : 1 ≤ diam (A : Set ℝ²) := one_le_diam hA
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := hA.2
  have hne0 : p0 ≠ q0 := by
    intro h
    rw [h, dist_self] at hpq0
    norm_num at hpq0
  have hcardB : 1 < B.card := by
    rw [hcard]
    exact Finset.one_lt_card.mpr ⟨p0, hp0, q0, hq0, hne0⟩
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp hcardB
  have hpair : ((B ×ˢ B).filter (fun z => z.1 ≠ z.2)).Nonempty :=
    ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0, hy0⟩, hxy0⟩⟩
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image ((B ×ˢ B).filter (fun z => z.1 ≠ z.2))
    (fun w => dist w.1 w.2) hpair
  have hz_mem := Finset.mem_filter.mp hz
  have hz1 : z.1 ∈ B := (Finset.mem_product.mp hz_mem.1).1
  have hz2 : z.2 ∈ B := (Finset.mem_product.mp hz_mem.1).2
  have hzne : z.1 ≠ z.2 := hz_mem.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = dist z.1 z.2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact hsep z.1 hz1 z.2 hz2 hzne
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.mpr hm0.le
  have hmle : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → m ≤ dist x y := by
    intro x hx y hy hxy
    rw [hm]
    exact hzmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
  have hds : ∀ x y : ℝ², dist (m⁻¹ • x) (m⁻¹ • y) = m⁻¹ * dist x y := by
    intro x y
    rw [dist_smul₀, Real.norm_of_nonneg hmi]
  have hinj : Set.InjOn (fun x : ℝ² => m⁻¹ • x) B := by
    intro x _ y _ hxy
    exact smul_right_injective ℝ² (inv_ne_zero hm0.ne') hxy
  have hB'card : (B.image (fun x : ℝ² => m⁻¹ • x)).card = A.card := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hB'sep : ∀ u ∈ B.image (fun x : ℝ² => m⁻¹ • x),
      ∀ w ∈ B.image (fun x : ℝ² => m⁻¹ • x), u ≠ w → dist u w ≥ 1 := by
    intro u hu w hw huw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := fun h => huw (by rw [h])
    have hle : m ≤ dist x y := hmle x hx y hy hxy
    show 1 ≤ dist (m⁻¹ • x) (m⁻¹ • y)
    rw [hds]
    calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm0.ne').symm
      _ ≤ m⁻¹ * dist x y := mul_le_mul_of_nonneg_left hle hmi
  have hB'unit : ∃ u ∈ B.image (fun x : ℝ² => m⁻¹ • x),
      ∃ w ∈ B.image (fun x : ℝ² => m⁻¹ • x), dist u w = 1 := by
    refine ⟨m⁻¹ • z.1, Finset.mem_image_of_mem (fun x : ℝ² => m⁻¹ • x) hz1,
      m⁻¹ • z.2, Finset.mem_image_of_mem (fun x : ℝ² => m⁻¹ • x) hz2, ?_⟩
    rw [hds, ← hm]
    exact inv_mul_cancel₀ hm0.ne'
  have hB'mem : B.image (fun x : ℝ² => m⁻¹ • x) ∈
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} :=
    ⟨hB'card, hB'sep, hB'unit⟩
  have h1 : diam (A : Set ℝ²) ≤
      diam ((B.image (fun x : ℝ² => m⁻¹ • x) : Finset ℝ²) : Set ℝ²) := hmin hB'mem
  have h2 : diam ((B.image (fun x : ℝ² => m⁻¹ • x) : Finset ℝ²) : Set ℝ²) ≤
      m⁻¹ * diam (B : Set ℝ²) := by
    refine diam_le_of_forall_dist_le (mul_nonneg hmi diam_nonneg) ?_
    intro u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    show dist (m⁻¹ • x) (m⁻¹ • y) ≤ m⁻¹ * diam (B : Set ℝ²)
    rw [hds]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) hmi
  have h3 : m * diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := by
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hm0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at h
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hgt' : 1 < m := not_le.mp hgt
    nlinarith [mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hD)]
  have hm_eq : m = 1 := le_antisymm hm_le hm1
  refine ⟨⟨fun p hp q hq hpq => hsep p hp q hq hpq, z.1, hz1, z.2, hz2, ?_⟩,
    le_antisymm hdiam ?_⟩
  · rw [← hm, hm_eq]
  · rw [hm_eq, one_mul] at h3
    exact h3
end E99.ContactMinimal
namespace E99.Skeleton
lemma exists_dist_eq_diam {A : Finset ℝ²} (hA : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun w : ℝ² × ℝ² => dist w.1 w.2)
    (hA.product hA)
  obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
  refine ⟨z.1, hz1, z.2, hz2, le_antisymm
    (dist_le_diam_of_mem A.finite_toSet.isBounded hz1 hz2) ?_⟩
  refine diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => ?_
  exact hmax (x, y) (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩)
end E99.Skeleton

/-! Exact-cardinality exchanges for the planar diameter minimization in Erdős 99. -/

open Set Metric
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
#eval Lean.versionString

open Set Metric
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

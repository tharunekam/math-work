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




open Set Metric
open scoped Classical BigOperators

namespace W57.SparseSitesTwo

/-- Radial distances are small enough to remove one unit at each endpoint and still
retain at least half the separation whenever both radii are at least two. -/
private theorem radial_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    dist (a • u) (b • v) ≤ 2 * dist ((a-1) • u) ((b-1) • v) := by
  have chord (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (s • u) (t • v) ^ 2 = (s-t)^2 + s*t*‖u-v‖^2 := by
    simp only [dist_eq_norm,norm_sub_sq_real, norm_smul,Real.norm_of_nonneg hs,
      Real.norm_of_nonneg ht, real_inner_smul_left,real_inner_smul_right,hu,hv]
    ring
  have hprod : a*b ≤ 4*((a-1)*(b-1)) := by
    calc
      a*b ≤ (2*(a-1))*(2*(b-1)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = _ := by ring
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow,chord a b (by linarith) (by linarith),chord (a-1) (b-1) (by linarith) (by linarith)]
  nlinarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖u-v‖)]

/-- Moving toward the common anchor by exactly one unit is co-Lipschitz with
constant two on the complement of its open radius-two ball. -/
theorem common_anchor_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o p r : E} (hp : 2 ≤ dist p o) (hr : 2 ≤ dist r o) :
    dist p r ≤ 2*dist ((1-(dist p o)⁻¹) • p + (dist p o)⁻¹ • o)
      ((1-(dist r o)⁻¹) • r + (dist r o)⁻¹ • o) := by
  let rad (x : E) := dist x o
  let dir (x : E) := (rad x)⁻¹ • (x-o)
  let T (x : E) := (1-(rad x)⁻¹) • x + (rad x)⁻¹ • o
  have rep {x : E} (hx : 2 ≤ rad x) :
      ‖dir x‖ = 1 ∧ rad x • dir x = x-o ∧ (rad x-1) • dir x = T x-o := by
    have hpos : 0 < rad x := by linarith
    have hone : rad x * (rad x)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have hmul : (rad x - 1) * (rad x)⁻¹ = 1 - (rad x)⁻¹ := by
      rw [sub_mul, hone,one_mul]
    constructor
    · rw [show dir x = (rad x)⁻¹ • (x-o) by rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        ← dist_eq_norm]
      exact inv_mul_cancel₀ hpos.ne'
    constructor
    · rw [show dir x = (rad x)⁻¹ • (x-o) by rfl,smul_smul,hone,one_smul]
    · dsimp only [dir,T]
      rw [smul_smul,hmul]
      module
  obtain ⟨hpu,hp0,hp1⟩ := rep hp
  obtain ⟨hru,hr0,hr1⟩ := rep hr
  have h := radial_half hpu hru hp hr
  rw [hp0,hr0,hp1,hr1,dist_sub_right,dist_sub_right] at h
  exact h


/-- Sites having no other point of the configuration at distance strictly below two. -/
noncomputable def sparse (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun x => ∀ y ∈ A, x ≠ y → 2 ≤ dist x y)

/-- The number of sparse sites is strictly less than the cardinality of every
vertex cover of the original diameter pairs. No triangle-freeness is assumed. -/
theorem card_lt_cover {A H : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H) :
    (sparse A).card < H.card := by
  classical
  let D := diam (A : Set ℝ²)
  let F := sparse A
  obtain ⟨o,ho,b,hb,hub⟩ := hA.2
  have hob : o ≠ b := by intro h; rw [h,dist_self] at hub; norm_num at hub
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (E99.ContactMinimal.one_le_diam hA)
  have original {p : ℝ²} (hp : p ∈ F) : p ∈ A := (Finset.mem_filter.mp hp).1
  have spaced {p : ℝ²} (hp : p ∈ F) {x : ℝ²} (hx : x ∈ A) (hne : p ≠ x) :
      2 ≤ dist p x := (Finset.mem_filter.mp hp).2 x hx hne
  have not_anchor {p : ℝ²} (hp : p ∈ F) : p ≠ o := by
    intro he
    subst p
    have h := spaced hp hb hob
    linarith only [hub,h]
  let a (p : ℝ²) : ℝ := (dist p o)⁻¹
  let insertAt (p : ℝ²) : ℝ² := (1-a p) • p + a p • o
  have coeff {p : ℝ²} (hp : p ∈ F) : 0 < a p ∧ a p < 1 ∧ a p * dist p o = 1 := by
    have h3 := spaced hp ho (not_anchor hp)
    have hd : 0 < dist p o := by linarith
    have hprod : a p * dist p o = 1 := inv_mul_cancel₀ hd.ne'
    refine ⟨inv_pos.mpr hd, ?_, hprod⟩
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn hd.le
    linarith only [hprod,hm,h3]
  have move_one {p : ℝ²} (hp : p ∈ F) : dist (insertAt p) p = 1 := by
    have hvec : insertAt p - p = a p • (o-p) := by dsimp only [insertAt]; module
    rw [dist_eq_norm,hvec,norm_smul, Real.norm_of_nonneg (coeff hp).1.le,
      ← dist_eq_norm,dist_comm o p]
    exact (coeff hp).2.2
  have move_inside {p c : ℝ²} (hp : p ∈ F) (hpc : dist p c ≤ D) (hoc : dist o c ≤ D) :
      dist (insertAt p) c < D := by
    exact combo_mem_ball_of_ne (mem_closedBall.mpr hpc) (mem_closedBall.mpr hoc)
      (not_anchor hp) (sub_pos.mpr (coeff hp).2.1) (coeff hp).1 (by ring)
  have inside_old {p x : ℝ²} (hp : p ∈ F) (hx : x ∈ A) : dist (insertAt p) x < D :=
    move_inside hp (dist_le_diam_of_mem A.finite_toSet.isBounded (original hp) hx)
      (dist_le_diam_of_mem A.finite_toSet.isBounded ho hx)
  have inside_new {p r : ℝ²} (hp : p ∈ F) (hr : r ∈ F) : dist (insertAt p) (insertAt r) < D := by
    apply move_inside hp
    · rw [dist_comm]
      exact (inside_old hr (original hp)).le
    · rw [dist_comm]
      exact (inside_old hr ho).le
  have sep_old {p x : ℝ²} (hp : p ∈ F) (hx : x ∈ A) : 1 ≤ dist (insertAt p) x := by
    rcases eq_or_ne p x with h | h
    · rw [← h,move_one hp]
    · have ht := dist_triangle x (insertAt p) p
      rw [dist_comm x p, dist_comm x (insertAt p), move_one hp] at ht
      linarith only [ht,spaced hp hx h]
  have sep_new {p r : ℝ²} (hp : p ∈ F) (hr : r ∈ F) (hne : p ≠ r) :
      1 ≤ dist (insertAt p) (insertAt r) := by
    have h := common_anchor_half (spaced hp ho (not_anchor hp)) (spaced hr ho (not_anchor hr))
    change dist p r ≤ 2 * dist (insertAt p) (insertAt r) at h
    linarith only [h,spaced hp (original hr) hne]
  have hinj : Set.InjOn insertAt (F : Set ℝ²) := by
    intro p hp r hr h
    by_contra hne
    have hs := sep_new hp hr hne
    rw [h,dist_self] at hs
    linarith
  let Q := F.image insertAt
  have hcardQ : Q.card = F.card := Finset.card_image_of_injOn hinj
  let X (_ : Fin 1) := Q
  let S := A \ H
  have hfixed (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hne : p ≠ q) :
      1 ≤ dist p q ∧ dist p q < D := by
    obtain ⟨hpA,hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hqA,hqH⟩ := Finset.mem_sdiff.mp hq
    exact ⟨hA.1 p hpA q hqA hne,lt_of_le_of_ne
      (dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA) (fun h =>
        (hcover p hpA q hqA h).elim hpH hqH)⟩
  have pockets : W57.PocketExchange.PocketBounds S X D := by
    constructor
    · intro _ z hz w hw hne
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨sep_new hp hr (fun h => hne (congrArg insertAt h)),inside_new hp hr⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · intro x hx _ z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      rw [dist_comm x (insertAt p)]
      exact ⟨sep_old hp (Finset.mem_sdiff.mp hx).1, inside_old hp (Finset.mem_sdiff.mp hx).1⟩
  by_contra! h
  have hc : A.card ≤ S.card + ∑ i, (X i).card := by
    have hsum : (∑ i, (X i).card) = F.card := by simp [X,hcardQ]
    change A.card ≤ (A \ H).card + _
    rw [Finset.card_sdiff_of_subset hHA,hsum]
    have hle := Finset.card_le_card hHA
    change H.card ≤ F.card at h
    omega
  obtain ⟨B,hcard,hsep,hdiam⟩ := W57.PocketExchange.exists_exact_trial hD
    (Finset.card_pos.mpr ⟨o,ho⟩) hc hfixed pockets
  exact hdiam.ne (E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hmin hcard hsep hdiam.le).2

#print axioms card_lt_cover

end W57.SparseSitesTwo

open Set Metric
open scoped Classical BigOperators

namespace W57.WeightedSparse

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def slide (o : E) (s : ℝ) (x : E) : E :=
  (1-s / dist x o) • x + (s / dist x o) • o

/-- A radial inward motion by s loses at most half the separation beyond radius 2s. -/
theorem dist_le_twice_slide {o p r : E} {s : ℝ} (hs : 0 < s)
    (hp : 2*s ≤ dist p o) (hr : 2*s ≤ dist r o) :
    dist p r ≤ 2*dist (slide o s p) (slide o s r) := by
  let f (x : E) := s⁻¹ • x
  have hd (x y : E) : dist (f x) (f y) = s⁻¹ * dist x y := by
    dsimp only [f]
    rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have radii {x : E} (hx : 2*s ≤ dist x o) : 2 ≤ dist (f x) (f o) := by
    rw [hd,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hs).2 hx
  have commute (x : E) :
      (1-(dist (f x) (f o))⁻¹) • (f x) + (dist (f x) (f o))⁻¹ • (f o) =
      f (slide o s x) := by
    rw [hd,show (s⁻¹ * dist x o)⁻¹ = s / dist x o by
      simp [div_eq_mul_inv,mul_comm]]
    dsimp only [slide,f]
    rw [smul_add,smul_comm s⁻¹ (1-s / dist x o),smul_comm s⁻¹ (s / dist x o)]
  have h := W57.SparseSitesTwo.common_anchor_half (radii hp) (radii hr)
  rw [commute p,commute r,hd,hd] at h
  have he : s⁻¹ * dist p r ≤ s⁻¹ * (2*dist (slide o s p) (slide o s r)) := by
    linarith only [h]
  exact (le_of_mul_le_mul_left he (inv_pos.mpr hs))

private theorem amount {o p : E} {s : ℝ} (hs : 0 ≤ s) (hd : 0 < dist p o) :
    dist (slide o s p) p = s := by
  have hv : slide o s p - p = (s / dist p o) • (o-p) := by unfold slide; module
  rw [dist_eq_norm,hv,norm_smul,Real.norm_of_nonneg (div_nonneg hs hd.le),
    ← dist_eq_norm,dist_comm o p,div_mul_cancel₀ _ hd.ne']

end Radial

/-- Each site may receive one new site for every two units of certified
clearance. The total number of these slots is smaller than every diameter cover. -/
theorem sum_lt_cover {A H : Finset ℝ²} (m : ℝ² → ℕ) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hclear : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 2 * (m p : ℝ) ≤ dist p q)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H) :
    ∑ p ∈ A, m p < H.card := by
  classical
  let D := diam (A : Set ℝ²)
  obtain ⟨o,ho,b,hb,hub⟩ := hA.2
  have hob : o ≠ b := by intro h; rw [h,dist_self] at hub; norm_num at hub
  let slots : Finset (Σ _ : ℝ², ℕ) := A.sigma (fun p => Finset.Icc 1 (m p))
  let ins (u : Σ _ : ℝ², ℕ) := slide o (u.2:ℝ) u.1
  have site {u} (hu : u ∈ slots) : u.1 ∈ A := (Finset.mem_sigma.mp hu).1
  have bounds {u} (hu : u ∈ slots) : 1 ≤ (u.2:ℝ) ∧ (u.2:ℝ) ≤ m u.1 := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hu).2
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have clearance {u} (hu : u ∈ slots) {x : ℝ²} (hx : x ∈ A) (hne : u.1 ≠ x) :
      2 * (u.2:ℝ) ≤ dist u.1 x := by
    linarith only [(bounds hu).2,hclear _ (site hu) x hx hne]
  have ne_anchor {u} (hu : u ∈ slots) : u.1 ≠ o := by
    intro he
    have h := clearance hu hb (by rw [he]; exact hob)
    rw [he,hub] at h
    linarith only [h,(bounds hu).1]
  have radius {u} (hu : u ∈ slots) : 2*(u.2:ℝ) ≤ dist u.1 o :=
    clearance hu ho (ne_anchor hu)
  have shift {u} (hu : u ∈ slots) : dist (ins u) u.1 = (u.2:ℝ) :=
    amount (Nat.cast_nonneg _) (dist_pos.mpr (ne_anchor hu))
  have inside {u} (hu : u ∈ slots) {c : ℝ²} (hpc : dist u.1 c ≤ D) (hoc : dist o c ≤ D) :
      dist (ins u) c < D := by
    have hp := dist_pos.mpr (ne_anchor hu)
    have hlt : (u.2:ℝ) / dist u.1 o < 1 := (div_lt_one hp).2
      (by linarith only [(bounds hu).1,radius hu])
    have hpos : 0 < (u.2:ℝ) := by linarith only [(bounds hu).1]
    exact combo_mem_ball_of_ne (mem_closedBall.mpr hpc) (mem_closedBall.mpr hoc)
      (ne_anchor hu) (sub_pos.mpr hlt) (div_pos hpos hp) (by ring)
  have inside_old {u} (hu : u ∈ slots) {x} (hx : x ∈ A) : dist (ins u) x < D :=
    inside hu (dist_le_diam_of_mem A.finite_toSet.isBounded (site hu) hx)
      (dist_le_diam_of_mem A.finite_toSet.isBounded ho hx)
  have inside_new {u v} (hu : u ∈ slots) (hv : v ∈ slots) : dist (ins u) (ins v) < D := by
    apply inside hu
    · rw [dist_comm]; exact (inside_old hv (site hu)).le
    · rw [dist_comm]; exact (inside_old hv ho).le
  have sep_old {u} (hu : u ∈ slots) {x} (hx : x ∈ A) : 1 ≤ dist (ins u) x := by
    rcases eq_or_ne u.1 x with h | h
    · rw [← h,shift hu]; exact (bounds hu).1
    · have ht := dist_triangle x (ins u) u.1
      rw [dist_comm x u.1,dist_comm x (ins u),shift hu] at ht
      linarith only [ht,(bounds hu).1,clearance hu hx h]
  have gap {i j : ℕ} (h : i < j) : (i:ℝ)+1 ≤ (j:ℝ) := by
    exact_mod_cast (show i+1 ≤ j by omega)
  have sep_unequal {u v} (hu : u ∈ slots) (hv : v ∈ slots) (hj : u.2 < v.2) :
      1 ≤ dist (ins u) (ins v) := by
    have hj' := gap hj
    by_cases he : u.1 = v.1
    · have ht := dist_triangle (ins v) (ins u) u.1
      rw [he,shift hv,dist_comm (ins v) (ins u),← he,shift hu] at ht
      linarith only [ht,hj']
    · have h₁ := dist_triangle v.1 (ins v) u.1
      have h₂ := dist_triangle (ins v) (ins u) u.1
      rw [dist_comm v.1 (ins v),shift hv] at h₁
      rw [dist_comm (ins v) (ins u),shift hu] at h₂
      linarith only [h₁,h₂,hj',clearance hv (site hu) (Ne.symm he)]
  have sep_new {u v} (hu : u ∈ slots) (hv : v ∈ slots) (hne : u ≠ v) :
      1 ≤ dist (ins u) (ins v) := by
    rcases lt_trichotomy u.2 v.2 with h | h | h
    · exact sep_unequal hu hv h
    · have hp : u.1 ≠ v.1 := by
        intro hsite
        cases u with | mk p j =>
          cases v with | mk r l =>
            dsimp at hsite h; subst r; subst l; exact hne rfl
      have hrad : 2*(u.2:ℝ) ≤ dist v.1 o := by rw [h]; exact radius hv
      have hc := dist_le_twice_slide (o := o) (by linarith only [(bounds hu).1] : 0 < (u.2:ℝ))
        (radius hu) hrad
      have hh : slide o (u.2:ℝ) v.1 = ins v := by rw [h]
      rw [hh] at hc
      change dist u.1 v.1 ≤ 2*dist (ins u) (ins v) at hc
      linarith only [hc,clearance hu (site hv) hp,(bounds hu).1]
    · rw [dist_comm]; exact sep_unequal hv hu h
  have hinj : Set.InjOn ins (slots : Set (Σ _ : ℝ², ℕ)) := by
    intro u hu v hv h
    by_contra hne
    have hs := sep_new hu hv hne
    rw [h,dist_self] at hs
    linarith
  let Q := slots.image ins
  have hcardQ : Q.card = ∑ p ∈ A, m p := by
    rw [show Q.card = slots.card from Finset.card_image_of_injOn hinj]
    simp [slots,Finset.card_sigma,Nat.card_Icc]
  let X (_ : Fin 1) := Q
  let S := A \ H
  have hfixed (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hne : p ≠ q) :
      1 ≤ dist p q ∧ dist p q < D := by
    obtain ⟨hpA,hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hqA,hqH⟩ := Finset.mem_sdiff.mp hq
    exact ⟨hA.1 p hpA q hqA hne,lt_of_le_of_ne
      (dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA) (fun h =>
        (hcover p hpA q hqA h).elim hpH hqH)⟩
  have pockets : W57.PocketExchange.PocketBounds S X D := by
    constructor
    · intro _ z hz w hw hne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨sep_new hu hv (fun h => hne (congrArg ins h)),inside_new hu hv⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · intro x hx _ z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      rw [dist_comm x (ins u)]
      exact ⟨sep_old hu (Finset.mem_sdiff.mp hx).1,inside_old hu (Finset.mem_sdiff.mp hx).1⟩
  by_contra! h
  have hc : A.card ≤ S.card + ∑ i, (X i).card := by
    have hsum : (∑ i, (X i).card) = ∑ p ∈ A, m p := by simp [X,hcardQ]
    change A.card ≤ (A \ H).card + _
    rw [Finset.card_sdiff_of_subset hHA,hsum]
    have hle := Finset.card_le_card hHA
    omega
  have hD := lt_of_lt_of_le zero_lt_one (E99.ContactMinimal.one_le_diam hA)
  obtain ⟨B,hcard,hsep,hdiam⟩ := W57.PocketExchange.exists_exact_trial hD
    (Finset.card_pos.mpr ⟨o,ho⟩) hc hfixed pockets
  exact hdiam.ne (E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hmin hcard hsep hdiam.le).2

#print axioms sum_lt_cover

end W57.WeightedSparse

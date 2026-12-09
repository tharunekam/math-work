/-
SPDX-License-Identifier: Apache-2.0
Mechanically specialized from factory-ahmet-demirbas/erdos99-reduction at
6ac62e9246e8433fd5cec887b956282201c992be. Original proofs are by the Erdős 99
workstream, experiments E-12, E-19, E-27 and E-39 (Factory Droid). These
proofs use the work of Naveen Stewart, Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d. See the original SPDX license
and the source repository's LICENSE and NOTICE for full attribution.
https://github.com/factory-ahmet-demirbas/erdos99-reduction
https://github.com/Naveen18888/Erdos-99-Partial
Changes: select only the row-count dependency chain, replace global
contact-minimality with W57.Active.IsMinimal, route its preservation lemma
to the hereditary version, and give the resulting declarations fresh names.
All unchanged declarations are imported from their original modules.
-/
import SkeletonChain.SkeletonMain
import W57Active


namespace E99.ContactMinimal

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology

-- SRC/SkeletonChain/ContactMinimal.lean, lines 517–530.
theorem perturbation_strong_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) := by
  obtain ⟨t, -, ht⟩ := exists_motion hA.1.2.1 v hunit hdiam
  obtain ⟨h1, h2⟩ := W57.Active.IsMinimal.contacts_preserved hA (fun p => p + t • v p)
    (fun p hp q hq => (ht p hp q hq).1)
    (fun p hp q hq h => ((ht p hp q hq).2.1.mp h).1)
    (fun p hp q hq => (ht p hp q hq).2.2.1)
    (fun p hp q hq h => ((ht p hp q hq).2.2.2.mp h).1)
  exact ⟨fun p hp q hq h => ((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2,
    fun p hp q hq h => ((ht p hp q hq).2.2.2.mp (h2 p hp q hq h)).2⟩

-- SRC/SkeletonChain/ContactMinimal.lean, lines 535–539.
theorem perturbation_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q :=
  (perturbation_strong_w57Active hA v hunit (fun p hp q hq h => Or.inl (hdiam p hp q hq h))).1

-- SRC/SkeletonChain/ContactMinimal.lean, lines 564–600.
theorem exists_crossing_unit_pair_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (S : Set ℝ²)
    (hS : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → (p ∈ S ↔ q ∈ S))
    (hcross : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ p ∈ S ∧ q ∉ S)
    (w : ℝ²) (hw : w ≠ 0) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ p ∈ S ∧ q ∉ S ∧ ⟪p - q, w⟫_ℝ < 0 := by
  classical
  by_contra hcon
  have hcon' : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ S → q ∉ S → 0 ≤ ⟪p - q, w⟫_ℝ := by
    intro p hp q hq hpq hpS hqS
    by_contra hneg
    exact hcon ⟨p, hp, q, hq, hpq, hpS, hqS, not_le.mp hneg⟩
  obtain ⟨v, hv1, hv0⟩ : ∃ v : ℝ² → ℝ², (∀ x, x ∈ S → v x = w) ∧ (∀ x, x ∉ S → v x = 0) :=
    ⟨fun x => if x ∈ S then w else 0, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
    intro p hp q hq hpq
    by_cases hpS : p ∈ S
    · by_cases hqS : q ∈ S
      · exact le_of_eq (by rw [hv1 p hpS, hv1 q hqS, sub_self, inner_zero_right])
      · rw [hv1 p hpS, hv0 q hqS, sub_zero]
        exact hcon' p hp q hq hpq hpS hqS
    · by_cases hqS : q ∈ S
      · have h := hcon' q hq p hp (by rw [dist_comm]; exact hpq) hqS hpS
        have h2 : ⟪p - q, v p - v q⟫_ℝ = ⟪q - p, w⟫_ℝ := by
          rw [hv0 p hpS, hv1 q hqS, zero_sub, inner_neg_right, ← inner_neg_left, neg_sub]
        rw [h2]
        exact h
      · exact le_of_eq (by rw [hv0 p hpS, hv0 q hqS, sub_self, inner_zero_right])
  have hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q := by
    intro p hp q hq hpq
    by_cases hpS : p ∈ S
    · rw [hv1 p hpS, hv1 q ((hS p hp q hq hpq).mp hpS)]
    · rw [hv0 p hpS, hv0 q (fun h => hpS ((hS p hp q hq hpq).mpr h))]
  obtain ⟨p, hp, q, hq, hpq, hpS, hqS⟩ := hcross
  have h := perturbation_w57Active hA v hunit hdiam p hp q hq hpq
  rw [hv1 p hpS, hv0 q hqS] at h
  exact hw h

-- SRC/SkeletonChain/ContactMinimal.lean, lines 605–634.
theorem unit_neighbours_not_in_half_plane_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    {p : ℝ²} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²))
    (hpu : ∃ q ∈ A, dist p q = 1) (w : ℝ²) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < ⟪q - p, w⟫_ℝ := by
  have hS : ∀ a ∈ A, ∀ b ∈ A, dist a b = diam (A : Set ℝ²) →
      (a ∈ ({p} : Set ℝ²) ↔ b ∈ ({p} : Set ℝ²)) := by
    intro a ha b hb hab
    constructor
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h] at hab
      exact absurd hab (hpd b hb)
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h, dist_comm] at hab
      exact absurd hab (hpd a ha)
  obtain ⟨q, hq, hpq⟩ := hpu
  have hqp : q ∉ ({p} : Set ℝ²) := by
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, dist_self] at hpq
    norm_num at hpq
  obtain ⟨a, ha, b, hb, hab, haS, hbS, hneg⟩ := exists_crossing_unit_pair_w57Active hA {p} hS
    ⟨p, hp, q, hq, hpq, Set.mem_singleton p, hqp⟩ w hw
  rw [Set.mem_singleton_iff] at haS
  rw [haS] at hab hneg
  refine ⟨b, hb, hab, ?_⟩
  have h2 : ⟪b - p, w⟫_ℝ = -⟪p - b, w⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  linarith

end E99.ContactMinimal

namespace E99.StrictStress

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal

-- SRC/SkeletonChain/StrictStress.lean, lines 779–807.
theorem exists_diam_pair_of_unit_closed_w57Active {n : ℕ} {A S : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (hSA : S ⊆ A) (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ p ∈ S, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) := by
  classical
  by_contra hcon
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hne
  have hiff : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ S ↔ q ∈ S) := fun p hp q hq h =>
    ⟨fun hpS => hS p hpS q hq h, fun hqS => hS q hqS p hp ((dist_comm q p).trans h)⟩
  have h1 : (if p₀ ∈ S then p₀ else 0) = (if q₀ ∈ S then q₀ else 0) :=
    perturbation_w57Active hA (fun p => if p ∈ S then p else 0)
      (fun p hp q hq hpq => by
        show 0 ≤ ⟪p - q, (if p ∈ S then p else 0) - (if q ∈ S then q else 0)⟫_ℝ
        by_cases hpS : p ∈ S
        · rw [if_pos hpS, if_pos ((hiff p hp q hq hpq).mp hpS)]
          exact real_inner_self_nonneg
        · have hqS : q ∉ S := fun hqS => hpS ((hiff p hp q hq hpq).mpr hqS)
          have h0 : ⟪p - q, (0 : ℝ²) - 0⟫_ℝ = 0 := by rw [sub_zero, inner_zero_right]
          rw [if_neg hpS, if_neg hqS]
          exact le_of_eq h0.symm)
      (fun p hp q hq hpq => by
        have hpS : p ∉ S := fun hpS => hcon ⟨p, hpS, q, hq, hpq⟩
        have hqS : q ∉ S := fun hqS => hcon ⟨q, hqS, p, hp, (dist_comm q p).trans hpq⟩
        show (if p ∈ S then p else 0) = (if q ∈ S then q else 0)
        rw [if_neg hpS, if_neg hqS])
      p₀ (hSA hp₀) q₀ (hSA hq₀) hpq₀
  rw [if_pos hp₀, if_pos hq₀] at h1
  rw [h1, dist_self] at hpq₀
  exact zero_ne_one hpq₀

-- SRC/SkeletonChain/StrictStress.lean, lines 947–989.
theorem exists_unit_neighbour_of_diam_pair_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) :
    ∃ r ∈ A, dist p r = 1 := by
  classical
  by_contra hno
  have hno' : ∀ r ∈ A, dist p r ≠ 1 := fun r hr h => hno ⟨r, hr, h⟩
  have hd : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)
  have hne : ∀ b : ℝ², dist p b = diam (A : Set ℝ²) → b ≠ p := by
    intro b hb hbp
    rw [hbp, dist_self] at hb
    exact hd.ne hb
  obtain ⟨v, hv⟩ : ∃ v : ℝ² → ℝ², v = fun x => if x = p then q - p else 0 := ⟨_, rfl⟩
  have hvp : v p = q - p := by
    rw [hv]
    exact if_pos rfl
  have hvn : ∀ x, x ≠ p → v x = 0 := fun x hx => by
    rw [hv]
    exact if_neg hx
  have hunit : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → 0 ≤ ⟪a - b, v a - v b⟫_ℝ := by
    intro a ha b hb hab
    have hap : a ≠ p := fun h => hno' b hb (by rw [← h]; exact hab)
    have hbp : b ≠ p := fun h => hno' a ha (by rw [← h, dist_comm]; exact hab)
    simp only [hvn a hap, hvn b hbp, sub_zero, inner_zero_right, le_refl]
  have hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b = diam (A : Set ℝ²) →
      v a = v b ∨ ⟪a - b, v a - v b⟫_ℝ < 0 := by
    intro a ha b hb hab
    by_cases hap : a = p
    · rw [hap] at hab ⊢
      have h := inner_pos_of_diam_partners hd hb hq hab hpq
      right
      rw [hvp, hvn b (hne b hab), sub_zero, ← neg_sub b p, inner_neg_left]
      linarith
    · by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        have h := inner_pos_of_diam_partners hd ha hq ((dist_comm _ _).trans hab) hpq
        right
        rw [hvn a hap, hvp, zero_sub, inner_neg_right]
        linarith
      · left
        rw [hvn a hap, hvn b hbp]
  have key := (perturbation_strong_w57Active hA v hunit hdiam).2 p hp q hq hpq
  rw [hvp, hvn q (hne q hpq)] at key
  exact hne q hpq (sub_eq_zero.mp key)

end E99.StrictStress

namespace E99.Skeleton

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 179–183.
theorem mem_skeleton_of_dist_eq_diam_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) :
    p ∈ skeleton A ∧ q ∈ skeleton A :=
  ⟨mem_skeleton.mpr ⟨hp, exists_unit_neighbour_of_diam_pair_w57Active hA hp hq hpq⟩,
    mem_skeleton.mpr ⟨hq, exists_unit_neighbour_of_diam_pair_w57Active hA hq hp ((dist_comm q p).trans hpq)⟩⟩

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 204–212.
theorem diam_skeleton_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) :
    diam (skeleton A : Set ℝ²) = diam (A : Set ℝ²) := by
  refine le_antisymm
    (diam_mono (Finset.coe_subset.mpr (skeleton_subset A)) A.finite_toSet.isBounded) ?_
  obtain ⟨p0, hp0, -⟩ := hA.1.2.1.2
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_dist_eq_diam ⟨p0, hp0⟩
  obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam_w57Active hA hp hq hpq
  rw [← hpq]
  exact dist_le_diam_of_mem (skeleton A).finite_toSet.isBounded hpS hqS

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 256–258.
theorem ehyp_diam_skeleton_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) :
    Erdos99.diam (skeleton A) = diam (A : Set ℝ²) :=
  diam_skeleton_w57Active hA

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 273–282.
theorem diamPairs_edges_skeleton_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) :
    Erdos99.diamPairs (skeleton A) = Erdos99.diamPairs A := by
  have hd : Erdos99.diam (skeleton A) = Erdos99.diam A := diam_skeleton_w57Active hA
  ext e
  simp only [Erdos99.diamPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product, hd]
  constructor
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨z, ⟨⟨skeleton_subset A h1, skeleton_subset A h2⟩, h3, h4⟩, rfl⟩
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨z, ⟨mem_skeleton_of_dist_eq_diam_w57Active hA h1 h2 h4, h3, h4⟩, rfl⟩

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 353–358.
theorem skeleton_fan_of_not_diam_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) {x : ℝ²}
    (hx : x ∈ skeleton A) (hxd : ∀ q ∈ A, dist x q ≠ diam (A : Set ℝ²)) (w : ℝ²) (hw : w ≠ 0) :
    ∃ y ∈ skeleton A, dist x y = 1 ∧ 0 < ⟪y - x, w⟫_ℝ := by
  obtain ⟨hxA, hxu⟩ := mem_skeleton.mp hx
  obtain ⟨q, hq, hxq, hpos⟩ := unit_neighbours_not_in_half_plane_w57Active hA hxA hxd hxu w hw
  exact ⟨q, (mem_skeleton_of_dist_eq_one hxA hq hxq).2, hxq, hpos⟩

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 363–373.
theorem skeleton_boundary_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) :
    ∀ x ∈ skeleton A, x ∈ frontier (convexHull ℝ ((skeleton A : Finset ℝ²) : Set ℝ²)) →
      ∃ y ∈ skeleton A, dist x y = Erdos99.diam (skeleton A) := by
  intro x hx hfr
  rw [ehyp_diam_skeleton_w57Active hA]
  by_contra hno
  have hxd : ∀ q ∈ A, dist x q ≠ diam (A : Set ℝ²) := fun q hq h =>
    hno ⟨q, (mem_skeleton_of_dist_eq_diam_w57Active hA (skeleton_subset A hx) hq h).2, h⟩
  obtain ⟨w, hw, hsupp⟩ := exists_support_of_mem_frontier hfr
  obtain ⟨y, hy, -, hpos⟩ := skeleton_fan_of_not_diam_w57Active hA hx hxd w hw
  exact absurd (hsupp y hy) (not_le.mpr hpos)

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 376–386.
theorem mem_hullVertices_skeleton_of_dist_eq_diam_w57Active {n : ℕ} {A : Finset ℝ²}
    (hA : W57.Active.IsMinimal n A) {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : dist x y = diam (A : Set ℝ²)) : x ∈ Erdos99.hullVertices (skeleton A) := by
  obtain ⟨hxS, hyS⟩ := mem_skeleton_of_dist_eq_diam_w57Active hA hx hy hxy
  have hne : x ≠ y := by
    rintro rfl
    have h1 := one_le_diam hA.1.2.1
    rw [dist_self] at hxy
    linarith
  exact mem_hullVertices.mpr ⟨hxS, mem_extremePoints_of_dist_eq_diam hxS hyS
    (hxy.trans (diam_skeleton_w57Active hA).symm) hne⟩

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 389–401.
theorem mem_hullVertices_skeleton_iff_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    {x : ℝ²} : x ∈ Erdos99.hullVertices (skeleton A) ↔
      x ∈ A ∧ ∃ y ∈ A, dist x y = diam (A : Set ℝ²) := by
  constructor
  · intro hx
    obtain ⟨hxS, hext⟩ := mem_hullVertices.mp hx
    have hfr : x ∈ frontier (convexHull ℝ ((skeleton A : Finset ℝ²) : Set ℝ²)) :=
      ⟨subset_closure hext.1, fun hi =>
        Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
    obtain ⟨y, hy, hxy⟩ := skeleton_boundary_w57Active hA x hxS hfr
    exact ⟨skeleton_subset A hxS, y, skeleton_subset A hy, hxy.trans (ehyp_diam_skeleton_w57Active hA)⟩
  · rintro ⟨hx, y, hy, hxy⟩
    exact mem_hullVertices_skeleton_of_dist_eq_diam_w57Active hA hx hy hxy

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 432–488.
theorem skeleton_not_collinear_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (hn : 3 ≤ n) : ¬ Collinear ℝ ((skeleton A : Finset ℝ²) : Set ℝ²) := by
  intro hcol
  have hD := one_lt_diam hA.1 hn
  have hdiam : ∀ x ∈ skeleton A, ∃ y ∈ skeleton A, dist x y = diam (A : Set ℝ²) := by
    intro x hx
    by_contra hno
    have hxd : ∀ q ∈ A, dist x q ≠ diam (A : Set ℝ²) := fun q hq h =>
      hno ⟨q, (mem_skeleton_of_dist_eq_diam_w57Active hA (skeleton_subset A hx) hq h).2, h⟩
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hx)).mp hcol
    by_cases hv0 : v = 0
    · obtain ⟨y, hy, hxy⟩ := exists_unit_neighbour_of_mem_skeleton hx
      obtain ⟨r, hr⟩ := hv y (Finset.mem_coe.mpr hy)
      rw [hr, hv0, smul_zero, zero_vadd, dist_self] at hxy
      exact zero_ne_one hxy
    · obtain ⟨w, hw, hperp⟩ := exists_perp hv0
      obtain ⟨y, hy, -, hpos⟩ := skeleton_fan_of_not_diam_w57Active hA hx hxd w hw
      obtain ⟨r, hr⟩ := hv y (Finset.mem_coe.mpr hy)
      rw [hr, vadd_eq_add, add_sub_cancel_right, real_inner_smul_left, hperp, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  have hthree : ∀ a ∈ skeleton A, ∀ b ∈ skeleton A, ∀ c ∈ skeleton A, a ≠ b → b ≠ c →
      Wbtw ℝ a b c → False := by
    intro a ha b hb c hc hab hbc hw
    obtain ⟨y, hy, hby⟩ := hdiam b hb
    have hs : Sbtw ℝ a b c := ⟨hw, hab.symm, hbc⟩
    have hlt := hs.dist_lt_max_dist y
    have h1 : dist a y ≤ diam (A : Set ℝ²) :=
      dist_le_diam_of_mem A.finite_toSet.isBounded (skeleton_subset A ha) (skeleton_subset A hy)
    have h2 : dist c y ≤ diam (A : Set ℝ²) :=
      dist_le_diam_of_mem A.finite_toSet.isBounded (skeleton_subset A hc) (skeleton_subset A hy)
    rw [hby] at hlt
    exact absurd hlt (not_lt.mpr (max_le h1 h2))
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.1.2.1.2
  obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
  obtain ⟨y, hy, hpy⟩ := hdiam p hpS
  have hpq' : p ≠ q := by
    rintro rfl
    rw [dist_self] at hpq
    exact zero_ne_one hpq
  have hpy' : p ≠ y := by
    rintro rfl
    rw [dist_self] at hpy
    linarith
  have hqy : q ≠ y := by
    rintro rfl
    rw [hpq] at hpy
    linarith
  have hcol3 : Collinear ℝ ({p, q, y} : Set ℝ²) := hcol.subset (by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hpS
    · exact hqS
    · exact hy)
  rcases hcol3.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hthree p hpS q hqS y hy hpq' hqy h
  · exact hthree q hqS y hy p hpS hqy hpy'.symm h
  · exact hthree y hy p hpS q hqS hpy'.symm hpq' h

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 611–632.
theorem locking_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) {δ : ℝ} (hδ : IsGap A δ)
    (f : ℝ² → ℝ²) (hf : ∀ p ∈ A, dist (f p) p < δ / 4) :
    ((∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q)) ∧
        ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²)) ↔
      ((∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
        ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
          dist (f p) (f q) = diam (A : Set ℝ²)) := by
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  constructor
  · rintro ⟨hsep, hle⟩
    exact hA.contacts_preserved f hsep (hδ.dist_eq_one_imp hf) hle (hδ.dist_eq_diam_imp hD hf)
  · rintro ⟨hu, hd⟩
    refine ⟨fun p hp q hq hne => ?_, fun p hp q hq => ?_⟩
    · by_cases h1 : dist p q = 1
      · exact (hu p hp q hq h1).ge
      · exact (hδ.one_lt_dist hf hp hq hne h1).le
    · by_cases hne : p = q
      · rw [hne, dist_self]
        exact hD.le
      · by_cases h1 : dist p q = diam (A : Set ℝ²)
        · exact (hd p hp q hq h1).le
        · exact (hδ.dist_lt_diam hf hp hq hne h1).le

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 1141–1238.
theorem skeleton_connected_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) :
    (Erdos99.contactGraph (skeleton A)).Connected := by
  classical
  by_contra hcon
  have hDpos : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hbound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ diam (A : Set ℝ²) := fun x hx y hy =>
    dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hA.1.2.1.2
  have hne : (skeleton A).Nonempty := ⟨p₀, (mem_skeleton_of_dist_eq_one hp₀ hq₀ hpq₀).1⟩
  obtain ⟨T, hTY, hTcl, ⟨t₀, ht₀⟩, ⟨s₀, hs₀, hs₀T⟩, c, hc, hrel⟩ :=
    exists_release (skeleton_isSeparated hA.1) hne hcon
  have hTA : ∀ p ∈ T, p ∈ A := fun p hp => skeleton_subset A (hTY hp)
  -- `T` and its complement are closed under unit adjacency in `A`
  have hcl : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ T ↔ q ∈ T) := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
    exact ⟨fun h => hTcl p h q hqS hpq, fun h => hTcl q h p hpS (by rw [dist_comm]; exact hpq)⟩
  -- the velocity `c` on `T` and `0` elsewhere
  have hv := perturbation_strong_w57Active hA (fun x => if x ∈ T then c else 0) (by
    intro p hp q hq hpq
    have h : (if p ∈ T then c else 0) = if q ∈ T then c else 0 := by
      by_cases hpT : p ∈ T
      · rw [if_pos hpT, if_pos ((hcl p hp q hq hpq).mp hpT)]
      · rw [if_neg hpT, if_neg (fun h => hpT ((hcl p hp q hq hpq).mpr h))]
    rw [h, sub_self, inner_zero_right]) (by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam_w57Active hA hp hq hpq
    have hpH : p ∈ Erdos99.hullVertices (skeleton A) :=
      (mem_hullVertices_skeleton_iff_w57Active hA).mpr ⟨hp, q, hq, hpq⟩
    have hqH : q ∈ Erdos99.hullVertices (skeleton A) :=
      (mem_hullVertices_skeleton_iff_w57Active hA).mpr ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    by_cases hpT : p ∈ T
    · by_cases hqT : q ∈ T
      · left
        rw [if_pos hpT, if_pos hqT]
      · right
        rw [if_pos hpT, if_neg hqT, sub_zero]
        exact hrel p hpT q hqS hqT hpH hqH
    · by_cases hqT : q ∈ T
      · right
        rw [if_neg hpT, if_pos hqT, zero_sub, inner_neg_right, ← inner_neg_left, neg_sub]
        exact hrel q hqT p hpS hpT hqH hpH
      · left
        rw [if_neg hpT, if_neg hqT])
  -- no diametral pair joins `T` and its complement
  have hdcl : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → (p ∈ T ↔ q ∈ T) := by
    intro p hp q hq hpq
    have h := hv.2 p hp q hq hpq
    by_cases hpT : p ∈ T
    · by_cases hqT : q ∈ T
      · exact ⟨fun _ => hqT, fun _ => hpT⟩
      · rw [if_pos hpT, if_neg hqT] at h
        exact absurd h hc
    · by_cases hqT : q ∈ T
      · rw [if_neg hpT, if_pos hqT] at h
        exact absurd h.symm hc
      · exact ⟨fun h' => absurd h' hpT, fun h' => absurd h' hqT⟩
  -- a diametral pair inside `T`
  obtain ⟨t₁, ht₁A, ht₁⟩ := exists_unit_neighbour_of_mem_skeleton (hTY ht₀)
  have ht₀A := hTA t₀ ht₀
  obtain ⟨a, haT, a', ha'A, haa'⟩ := exists_diam_pair_of_unit_closed_w57Active hA
    (S := T) (fun p hp => hTA p hp) (fun p hp q hq hpq => (hcl p (hTA p hp) q hq hpq).mp hp)
    ⟨t₀, ht₀, t₁, (hcl t₀ ht₀A t₁ (skeleton_subset A ht₁A) ht₁).mp ht₀, ht₁⟩
  have haA := hTA a haT
  have ha'T : a' ∈ T := (hdcl a haA a' ha'A haa').mp haT
  -- a diametral pair inside the complement of `T` in the skeleton
  obtain ⟨s₁, hs₁S, hs₁⟩ := exists_unit_neighbour_of_mem_skeleton hs₀
  have hs₀A := skeleton_subset A hs₀
  have hs₁A := skeleton_subset A hs₁S
  have hU : ∀ p : ℝ², p ∈ (skeleton A).filter (fun p => p ∉ T) ↔ p ∈ skeleton A ∧ p ∉ T :=
    fun p => Finset.mem_filter
  obtain ⟨b, hbU, b', hb'A, hbb'⟩ := exists_diam_pair_of_unit_closed_w57Active hA
    (S := (skeleton A).filter (fun p => p ∉ T))
    (fun p hp => skeleton_subset A ((hU p).1 hp).1)
    (fun p hp q hq hpq => by
      obtain ⟨hpS, hpT⟩ := (hU p).1 hp
      have hpA := skeleton_subset A hpS
      exact (hU q).2 ⟨(mem_skeleton_of_dist_eq_one hpA hq hpq).2,
        fun h => hpT ((hcl p hpA q hq hpq).mpr h)⟩)
    ⟨s₀, (hU s₀).2 ⟨hs₀, hs₀T⟩, s₁, (hU s₁).2 ⟨hs₁S,
      fun h => hs₀T ((hcl s₀ hs₀A s₁ hs₁A hs₁).mpr h)⟩, hs₁⟩
  obtain ⟨hbS, hbT⟩ := (hU b).1 hbU
  have hbA := skeleton_subset A hbS
  have hb'T : b' ∉ T := fun h => hbT ((hdcl b hbA b' hb'A hbb').mpr h)
  have hb'S : b' ∈ skeleton A := (mem_skeleton_of_dist_eq_diam_w57Active hA hbA hb'A hbb').2
  -- the four points are hull vertices of the skeleton
  have haH : a ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff_w57Active hA).mpr ⟨haA, a', ha'A, haa'⟩
  have ha'H : a' ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff_w57Active hA).mpr ⟨ha'A, a, haA, by rw [dist_comm]; exact haa'⟩
  have hbH : b ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff_w57Active hA).mpr ⟨hbA, b', hb'A, hbb'⟩
  have hb'H : b' ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff_w57Active hA).mpr ⟨hb'A, b, hbA, by rw [dist_comm]; exact hbb'⟩
  exact no_separated_diameters haa' hbb' (hbound a haA b hbA) (hbound a haA b' hb'A)
    (hbound a' ha'A b hbA) (hbound a' ha'A b' hb'A)
    (hrel a haT b hbS hbT haH hbH) (hrel a haT b' hb'S hb'T haH hb'H)
    (hrel a' ha'T b hbS hbT ha'H hbH) (hrel a' ha'T b' hb'S hb'T ha'H hb'H)

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 1948–1999.
lemma stressForm_self_eq_zero_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    {ω : ℝ² → ℝ² → ℝ} (hsymm : ∀ x y, ω x y = ω y x)
    (hsupp : ∀ x y, dist x y ≠ 1 → dist x y ≠ diam (A : Set ℝ²) → ω x y = 0)
    (heq : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0)
    {δ : ℝ} (hδ : IsGap A δ) {z : ℝ² → ℝ²} (hz : ∀ x ∈ A, ‖z x‖ < δ / 4)
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 1 ≤ dist (x + z x) (y + z y))
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) →
      dist (x + z x) (y + z y) ≤ diam (A : Set ℝ²)) :
    stressForm A ω z z = 0 := by
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hf : ∀ p ∈ A, dist (p + z p) p < δ / 4 := by
    intro p hp
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hz p hp
  have hlock := (locking_w57Active hA hδ (fun x => x + z x) hf).mp
    ⟨fun p hp q hq hne => by
        by_cases h1 : dist p q = 1
        · exact hU p hp q hq h1
        · exact (hδ.one_lt_dist (f := fun x => x + z x) hf hp hq hne h1).le,
      fun p hp q hq => by
        by_cases hne : p = q
        · rw [hne, dist_self]
          exact hD.le
        · by_cases h1 : dist p q = diam (A : Set ℝ²)
          · exact hT p hp q hq h1
          · exact (hδ.dist_lt_diam (f := fun x => x + z x) hf hp hq hne h1).le⟩
  have hu : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (p + z p) (q + z q) = 1 := hlock.1
  have hd : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      dist (p + z p) (q + z q) = diam (A : Set ℝ²) := hlock.2
  have hterm : ∀ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪z p.1 - z p.2, z p.1 - z p.2⟫_ℝ =
      -2 * (ω p.1 p.2 * ⟪p.1 - p.2, z p.1 - z p.2⟫_ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    by_cases h1 : dist p.1 p.2 = 1 ∨ dist p.1 p.2 = diam (A : Set ℝ²)
    · have hlen : dist (p.1 + z p.1) (p.2 + z p.2) = dist p.1 p.2 := by
        rcases h1 with h1 | h1
        · rw [h1]
          exact hu p.1 hp1 p.2 hp2 h1
        · rw [h1]
          exact hd p.1 hp1 p.2 hp2 h1
      have hsq : ‖(p.1 - p.2) + (z p.1 - z p.2)‖ ^ 2 = ‖p.1 - p.2‖ ^ 2 := by
        have h2 : (p.1 - p.2) + (z p.1 - z p.2) = (p.1 + z p.1) - (p.2 + z p.2) := by abel
        rw [h2, ← dist_eq_norm, ← dist_eq_norm, hlen]
      rw [norm_add_sq_real] at hsq
      rw [real_inner_self_eq_norm_sq]
      linear_combination ω p.1 p.2 * hsq
    · have h0 : ω p.1 p.2 = 0 :=
        hsupp p.1 p.2 (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h))
      rw [h0, zero_mul, zero_mul, mul_zero]
  unfold stressForm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_stress_inner_eq_zero hsymm heq z,
    mul_zero]

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 2022–2106.
theorem stressForm_flex_eq_zero_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (hext : SecondOrderExtension A) {ω : ℝ² → ℝ² → ℝ} (hsymm : ∀ x y, ω x y = ω y x)
    (hsupp : ∀ x y, dist x y ≠ 1 → dist x y ≠ diam (A : Set ℝ²) → ω x y = 0)
    (heq : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0)
    (hpsd : ∀ z : ℝ² → ℝ², 0 ≤ stressForm A ω z z)
    {v : ℝ² → ℝ²} (hv : IsFlex A v) (w : ℝ² → ℝ²) : stressForm A ω v w = 0 := by
  obtain ⟨M, δ₁, hδ₁, hz⟩ := hext v (fun x hx y hy hxy => (hv.1 x hx y hy hxy).ge)
    (fun x hx y hy hxy => (hv.2 x hx y hy hxy).le)
  obtain ⟨δ, hδ⟩ := exists_isGap hA.1.2.1.1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x ∈ A, ‖v x‖ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ p ∈ A ×ˢ A, |ω p.1 p.2| * ‖w p.1 - w p.2‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg fun x _ => norm_nonneg _
  have hc : 0 < |M| + N + 1 := by linarith [abs_nonneg M]
  have hδ₂ : 0 < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) :=
    lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
  have hbound : ∀ t : ℝ, 0 < t → t < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) →
      |stressForm A ω v w| ≤ (2 * M * K) * t := by
    intro t ht0 ht
    have ht1 : t < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t < δ / (4 * (|M| + N + 1)) :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨z, hzv, hzU, hzT⟩ := hz t ⟨ht0, ht1⟩
    -- the displacement `z` is small
    have hsmall : ∀ x ∈ A, ‖z x‖ < δ / 4 := by
      intro x hx
      have h1 : ‖z x‖ ≤ ‖z x - t • v x‖ + ‖t • v x‖ := by
        have h := norm_add_le (z x - t • v x) (t • v x)
        rw [sub_add_cancel] at h
        exact h
      have h2 : ‖t • v x‖ = t * ‖v x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h3 : ‖v x‖ ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun x => ‖v x‖) (fun y _ => norm_nonneg _) hx
      have h4 : M * t ^ 2 ≤ |M| * t := by
        have h5 : t ^ 2 ≤ t := by nlinarith
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
      have h6 : t * ‖v x‖ ≤ t * N := mul_le_mul_of_nonneg_left h3 ht0.le
      have h7 : t * (4 * (|M| + N + 1)) < δ := (lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
      have h8 := hzv x hx
      rw [h2] at h1
      linarith
    have hzz : stressForm A ω z z = 0 :=
      stressForm_self_eq_zero_w57Active hA hsymm hsupp heq hδ hsmall hzU hzT
    have hzw : stressForm A ω z w = 0 := stressForm_eq_zero_of_nonneg hpsd hzz w
    have hsplit := stressForm_eq_add A ω z v w t
    rw [hzw] at hsplit
    -- the remainder
    have hr : |stressForm A ω (fun x => z x - t • v x) w| ≤ 2 * (M * t ^ 2) * K := by
      unfold stressForm
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hK, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      beta_reduce
      rw [abs_mul]
      have h1 : |⟪z p.1 - t • v p.1 - (z p.2 - t • v p.2), w p.1 - w p.2⟫_ℝ| ≤
          ‖z p.1 - t • v p.1 - (z p.2 - t • v p.2)‖ * ‖w p.1 - w p.2‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖z p.1 - t • v p.1 - (z p.2 - t • v p.2)‖ ≤ 2 * (M * t ^ 2) := by
        have h := norm_sub_le (z p.1 - t • v p.1) (z p.2 - t • v p.2)
        linarith [hzv p.1 hp1, hzv p.2 hp2]
      have h3 : |ω p.1 p.2| * |⟪z p.1 - t • v p.1 - (z p.2 - t • v p.2), w p.1 - w p.2⟫_ℝ| ≤
          |ω p.1 p.2| * (2 * (M * t ^ 2) * ‖w p.1 - w p.2‖) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (abs_nonneg _)
      have h4 : |ω p.1 p.2| * (2 * (M * t ^ 2) * ‖w p.1 - w p.2‖) =
          2 * (M * t ^ 2) * (|ω p.1 p.2| * ‖w p.1 - w p.2‖) := by ring
      rw [← h4]
      exact h3
    have h5 : |t * stressForm A ω v w| = t * |stressForm A ω v w| := by
      rw [abs_mul, abs_of_pos ht0]
    have h6 : t * stressForm A ω v w = -stressForm A ω (fun x => z x - t • v x) w := by
      linarith
    have h7 : t * |stressForm A ω v w| ≤ t * ((2 * M * K) * t) := by
      rw [← h5, h6, abs_neg]
      have h8 : t * ((2 * M * K) * t) = 2 * (M * t ^ 2) * K := by ring
      rw [h8]
      exact hr
    exact le_of_mul_le_mul_left h7 ht0
  exact abs_nonpos_iff.mp (le_zero_of_forall_small hδ₂ hbound)

-- SRC/SkeletonChain/SkeletonEHyp.lean, lines 2164–2309.
theorem skeleton_rowCount_of_stress_aux_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (hsign : StressSign A) (hext : SecondOrderExtension A)
    (lam mu : ℝ² → ℝ² → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0)
    (hmuD : ∀ x y, dist x y ≠ diam (A : Set ℝ²) → mu x y = 0)
    (hlampos : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < lam x y)
    (heq : ∀ x ∈ A, ∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  classical
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hA.1.2.1.2
  obtain ⟨hp₀S, -⟩ := mem_skeleton_of_dist_eq_one hp₀ hq₀ hpq₀
  obtain ⟨L, hL1, -⟩ := exists_extension (ι := skeleton A) (M := ℝ²) (skeleton A) id
  -- the stress `ω = lam - mu`: symmetric, in equilibrium, with a positive semidefinite form
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ² → ℝ² → ℝ, ∀ x y, ω x y = lam x y - mu x y :=
    ⟨fun x y => lam x y - mu x y, fun _ _ => rfl⟩
  have hsymm : ∀ x y, ω x y = ω y x := fun x y => by
    rw [hω, hω, hlams x y, hmus x y]
  have hsupp : ∀ x y, dist x y ≠ 1 → dist x y ≠ diam (A : Set ℝ²) → ω x y = 0 :=
    fun x y h1 h2 => by rw [hω, hlam1 x y h1, hmuD x y h2, sub_zero]
  have heqω : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0 := by
    intro x hx
    have h : ∀ y ∈ A, ω x y • (x - y) = lam x y • (x - y) - mu x y • (x - y) :=
      fun y _ => by rw [hω, sub_smul]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, heq x hx, sub_self]
  have hpsd : ∀ z : ℝ² → ℝ², 0 ≤ stressForm A ω z z := by
    intro z
    have h := hsign lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z
    have h2 : stressForm A ω z z = ∑ x ∈ A, ∑ y ∈ A, lam x y * ‖z x - z y‖ ^ 2 -
        ∑ x ∈ A, ∑ y ∈ A, mu x y * ‖z x - z y‖ ^ 2 := by
      unfold stressForm
      rw [Finset.sum_product, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [hω, real_inner_self_eq_norm_sq]
      ring
    rw [h2]
    linarith
  -- the rows: the unit pairs and the diametral pairs of the skeleton
  have hrowU : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      Sum.inl s(p, q) ∈ (Erdos99.unitEdges (skeleton A)).disjSum
        (Erdos99.diamPairs (skeleton A)) := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
    exact Finset.inl_mem_disjSum.mpr (mk_mem_unitEdges.mpr ⟨hpS, hqS, hpq⟩)
  have hrowD : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      Sum.inr s(p, q) ∈ (Erdos99.unitEdges (skeleton A)).disjSum
        (Erdos99.diamPairs (skeleton A)) := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam_w57Active hA hp hq hpq
    have hne : p ≠ q := by
      rintro rfl
      rw [dist_self] at hpq
      exact hD.ne hpq
    exact Finset.inr_mem_disjSum.mpr
      (mk_mem_diamPairs hpS hqS hne (hpq.trans (ehyp_diam_skeleton_w57Active hA).symm))
  obtain ⟨lamS, hlamS⟩ : ∃ c : Sym2 ℝ² → ℝ, ∀ p q, c s(p, q) = lam p q :=
    ⟨Sym2.lift ⟨lam, hlams⟩, fun p q => Sym2.lift_mk _ p q⟩
  obtain ⟨muS, hmuS⟩ : ∃ c : Sym2 ℝ² → ℝ, ∀ p q, c s(p, q) = mu p q :=
    ⟨Sym2.lift ⟨mu, hmus⟩, fun p q => Sym2.lift_mk _ p q⟩
  obtain ⟨a, haU, haD⟩ : ∃ a : Sym2 ℝ² ⊕ Sym2 ℝ² → ((skeleton A → ℝ²) →ₗ[ℝ] ℝ),
      (∀ e u, a (Sum.inl e) u = edgeFunSym e (L u)) ∧
        ∀ e u, a (Sum.inr e) u = edgeFunSym e (L u) :=
    ⟨Sum.elim (fun e => (edgeFunSym e).comp L) (fun e => (edgeFunSym e).comp L),
      fun _ _ => rfl, fun _ _ => rfl⟩
  -- the map from the first-order flexes to the relations between the rows
  obtain ⟨Φ, hΦU, hΦD⟩ : ∃ Φ : Sym2 ℝ² ⊕ Sym2 ℝ² → ((skeleton A → ℝ²) →ₗ[ℝ] ℝ),
      (∀ e u, Φ (Sum.inl e) u = -lamS e * turnFunSym e (L u)) ∧
        ∀ e u, Φ (Sum.inr e) u = muS e / diam (A : Set ℝ²) ^ 2 * turnFunSym e (L u) :=
    ⟨Sum.elim (fun e => (-lamS e) • (turnFunSym e).comp L)
      (fun e => (muS e / diam (A : Set ℝ²) ^ 2) • (turnFunSym e).comp L),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hflex : ∀ v : skeleton A → ℝ²,
      (∀ e ∈ (Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A)),
        a e v = 0) → IsFlex A (L v) := by
    intro v hv
    refine ⟨fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_⟩
    · have h := hv _ (hrowU p hp q hq hpq)
      rw [haU, edgeFunSym_mk] at h
      exact h
    · have h := hv _ (hrowD p hp q hq hpq)
      rw [haD, edgeFunSym_mk] at h
      exact h
  have hcount := finrank_le_of_stress_map
    ((Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A))) a Φ
    (LinearMap.proj (⟨p₀, hp₀S⟩ : skeleton A) : (skeleton A → ℝ²) →ₗ[ℝ] ℝ²)
    (by
      intro v hv u
      have hfl := hflex v hv
      rw [Finset.sum_disjSum]
      simp only [haU, haD, hΦU, hΦD]
      rw [unitEdges_skeleton, diamPairs_edges_skeleton_w57Active hA]
      have h1 := two_mul_sum_unitEdges hlamS hlam1 hfl.1 (L u)
      have h2 := two_mul_sum_diamPairs hmuS hmuD hD hfl.2 (L u)
      have h3 := stressForm_flex_eq_zero_w57Active hA hext hsymm hsupp heqω hpsd hfl
        (fun x => quarterTurn (L u x))
      have h4 : stressForm A ω (L v) (fun x => quarterTurn (L u x)) =
          ∑ z ∈ A ×ˢ A, lam z.1 z.2 *
              ⟪L v z.1 - L v z.2, quarterTurn (L u z.1) - quarterTurn (L u z.2)⟫_ℝ -
            ∑ z ∈ A ×ˢ A, mu z.1 z.2 *
              ⟪L v z.1 - L v z.2, quarterTurn (L u z.1) - quarterTurn (L u z.2)⟫_ℝ := by
        unfold stressForm
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hω]
        ring
      linarith)
    (by
      intro v hv hΦv hgv
      -- a flex in the kernel of the map is constant along every unit pair
      have hedge : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → L v p = L v q := by
        intro p hp q hq hpq
        have hne : p - q ≠ 0 := by
          intro h0
          rw [sub_eq_zero] at h0
          rw [h0, dist_self] at hpq
          exact zero_ne_one hpq
        have h1 := hv _ (hrowU p hp q hq hpq)
        rw [haU, edgeFunSym_mk] at h1
        have h2 := hΦv _ (hrowU p hp q hq hpq)
        rw [hΦU, turnFunSym_mk, hlamS] at h2
        have h3 : ⟪p - q, quarterTurn (L v p - L v q)⟫_ℝ = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exact absurd (neg_eq_zero.mp h) (hlampos p hp q hq hpq).ne'
          · exact h
        exact sub_eq_zero.mp (eq_zero_of_inner_quarterTurn_eq_zero hne h1 h3)
      -- so it is constant on the skeleton, which is connected
      have hconst : ∀ x y : skeleton A,
          (Erdos99.contactGraph (skeleton A)).Reachable x y → L v x.1 = L v y.1 := by
        rintro x y ⟨w⟩
        induction w with
        | nil => rfl
        | @cons x y z hadj _ ih =>
          have hd : dist (x : ℝ²) y = 1 := hadj
          exact (hedge _ (skeleton_subset A x.2) _ (skeleton_subset A y.2) hd).trans ih
      funext i
      have h := hconst i ⟨p₀, hp₀S⟩ ((skeleton_connected_w57Active hA).preconnected _ _)
      rw [hL1 v i.1 i.2, hL1 v p₀ hp₀S] at h
      exact h.trans hgv)
  rw [finrank_fun_plane, Nat.card_eq_fintype_card, Fintype.card_coe,
    finrank_euclideanSpace_fin, Finset.card_disjSum] at hcount
  omega

end E99.Skeleton

namespace E99.SkeletonGlue

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.Skeleton

-- SRC/SkeletonChain/SkeletonGlue.lean, lines 83–84.
theorem separated_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun x hx y hy hxy => hA.1.2.1.1 x hx y hy hxy

-- SRC/SkeletonChain/SkeletonGlue.lean, lines 87–89.
theorem not_collinear_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) :
    ¬ Collinear ℝ (A : Set ℝ²) := fun h =>
  skeleton_not_collinear_w57Active hA hn (h.subset (Finset.coe_subset.2 (skeleton_subset A)))

-- SRC/SkeletonChain/SkeletonGlue.lean, lines 92–93.
theorem stressSign_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) :
    StressSign A := stressSign_of_separated (separated_w57Active hA) (not_collinear_w57Active hA hn)

-- SRC/SkeletonChain/SkeletonGlue.lean, lines 96–98.
theorem secondOrderExtension_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) :
    SecondOrderExtension A :=
  secondOrderExtension_of_separated (separated_w57Active hA) (not_collinear_w57Active hA hn)

-- SRC/SkeletonChain/SkeletonGlue.lean, lines 103–109.
theorem skeleton_rowCount_of_unitPositiveStress_w57Active {n : ℕ} {A : Finset ℝ²}
    (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) (hstress : HasUnitPositiveStress A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  obtain ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, heq⟩ := hstress
  exact skeleton_rowCount_of_stress_aux_w57Active hA (stressSign_w57Active hA hn) (secondOrderExtension_w57Active hA hn)
    lam mu hlam0 hmu0 hlams hmus hlam1 hmuD hlampos heq

-- SRC/SkeletonChain/SkeletonGlue.lean, lines 114–119.
theorem skeleton_rowCount_of_pointwiseStress_w57Active {n : ℕ} {A : Finset ℝ²}
    (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) (hstress : HasPointwiseStress A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  skeleton_rowCount_of_unitPositiveStress_w57Active hA hn
    (hasUnitPositiveStress_of_hasPointwiseStress hstress)

end E99.SkeletonGlue

namespace E99.PointwiseStress

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress E99.Skeleton

-- SRC/SkeletonChain/PointwiseStress.lean, lines 119–195.
theorem isFlex_of_admissible_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (hext : SecondOrderExtension A) {v : ℝ² → ℝ²}
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ ⟪x - y, v x - v y⟫_ℝ)
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) → ⟪x - y, v x - v y⟫_ℝ ≤ 0) :
    IsFlex A v := by
  obtain ⟨M, δ₁, hδ₁, hz⟩ := hext v hU hT
  obtain ⟨δ, hδ⟩ := exists_isGap hA.1.2.1.1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x ∈ A, ‖v x‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg fun x _ => norm_nonneg _
  have hvN : ∀ x ∈ A, ‖v x‖ ≤ N := by
    intro x hx
    rw [hN]
    exact Finset.single_le_sum (f := fun x => ‖v x‖) (fun y _ => norm_nonneg _) hx
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hc : 0 < |M| + N + 1 := by linarith [abs_nonneg M]
  have hδ₂ : 0 < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) :=
    lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
  have hbound : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) →
      ∀ t : ℝ, 0 < t → t < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) →
        |⟪p - q, v p - v q⟫_ℝ| ≤ (2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t := by
    intro p hp q hq hpq t ht0 ht
    have ht1 : t < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t < δ / (4 * (|M| + N + 1)) :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨z, hzv, hzU, hzT⟩ := hz t ⟨ht0, ht1⟩
    -- the displacement `z` is small
    have hsmall : ∀ x ∈ A, ‖z x‖ < δ / 4 := by
      intro x hx
      have h1 : ‖z x‖ ≤ ‖z x - t • v x‖ + ‖t • v x‖ := by
        have h := norm_add_le (z x - t • v x) (t • v x)
        rw [sub_add_cancel] at h
        exact h
      have h2 : ‖t • v x‖ = t * ‖v x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h4 : M * t ^ 2 ≤ |M| * t := by
        have h5 : t ^ 2 ≤ t := by nlinarith
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
      have h6 : t * ‖v x‖ ≤ t * N := mul_le_mul_of_nonneg_left (hvN x hx) ht0.le
      have h7 : t * (4 * (|M| + N + 1)) < δ := (lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
      have h8 := hzv x hx
      rw [h2] at h1
      linarith
    have hf : ∀ x ∈ A, dist (x + z x) x < δ / 4 := by
      intro x hx
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hsmall x hx
    -- so the configuration `x + z x` is feasible, and the locking principle applies
    have hlock := (locking_w57Active hA hδ (fun x => x + z x) hf).mp
      ⟨fun x hx y hy hne => by
          by_cases h1 : dist x y = 1
          · exact hzU x hx y hy h1
          · exact (hδ.one_lt_dist (f := fun x => x + z x) hf hx hy hne h1).le,
        fun x hx y hy => by
          by_cases hne : x = y
          · rw [hne, dist_self]
            exact hD.le
          · by_cases h1 : dist x y = diam (A : Set ℝ²)
            · exact hzT x hx y hy h1
            · exact (hδ.dist_lt_diam (f := fun x => x + z x) hf hx hy hne h1).le⟩
    have hlen : dist (p + z p) (q + z q) = dist p q := by
      rcases hpq with h1 | h1
      · rw [h1]
        exact hlock.1 p hp q hq h1
      · rw [h1]
        exact hlock.2 p hp q hq h1
    exact abs_inner_le_of_dist_eq ht0 ht2 hlen (hzv p hp) (hzv q hq) (hvN p hp) (hvN q hq)
  have hzero : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) →
      ⟪p - q, v p - v q⟫_ℝ = 0 := by
    intro p hp q hq hpq
    exact abs_eq_zero.mp (le_antisymm (le_zero_of_forall_small hδ₂ (hbound p hp q hq hpq))
      (abs_nonneg _))
  exact ⟨fun p hp q hq h => hzero p hp q hq (Or.inl h),
    fun p hp q hq h => hzero p hp q hq (Or.inr h)⟩

-- SRC/SkeletonChain/PointwiseStress.lean, lines 312–394.
theorem hasPointwiseStress_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A)
    (hext : SecondOrderExtension A) : HasPointwiseStress A := by
  have hmemU : ∀ z : ℝ² × ℝ², z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hmemT : ∀ z : ℝ² × ℝ²,
      z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)) ↔
        z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = diam (A : Set ℝ²) := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨μ₀, hμ₀, hsum⟩ := stiemke_pointwise
    (((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).disjSum
      ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)))) row (by
      intro v hv
      have hflex : IsFlex A v := isFlex_of_admissible_w57Active hA hext
        (fun x hx y hy hxy =>
          hv (Sum.inl (x, y)) (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx, hy, hxy⟩)))
        (fun x hx y hy hxy => by
          have h0 := hv (Sum.inr (x, y))
            (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx, hy, hxy⟩))
          rw [row_inr] at h0
          exact neg_nonneg.mp h0)
      intro e he
      rcases Finset.mem_disjSum.mp he with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := (hmemU z).mp hz
        rw [row_inl]
        exact hflex.1 z.1 h1 z.2 h2 h3
      · obtain ⟨h1, h2, h3⟩ := (hmemT z).mp hz
        rw [row_inr, hflex.2 z.1 h1 z.2 h2 h3, neg_zero])
  -- the two weights have the same virtual work on every field
  have hforce : ∀ v : ℝ² → ℝ²,
      ∑ x ∈ A, ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), v x⟫_ℝ =
        ∑ x ∈ A, ⟪∑ y ∈ A,
          symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y), v x⟫_ℝ := by
    intro v
    have h1 := hsum v
    rw [Finset.sum_disjSum] at h1
    have hU : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ (Sum.inl z) * row (Sum.inl z) v =
        ∑ x ∈ A, ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), v x⟫_ℝ :=
      sum_filter_eq_sum_force A 1 (fun z => μ₀ (Sum.inl z))
        (fun z hz => hμ₀ _ (Finset.inl_mem_disjSum.mpr hz)) v
    have hT : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)),
          μ₀ (Sum.inr z) * row (Sum.inr z) v =
        -∑ x ∈ A, ⟪∑ y ∈ A,
          symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y), v x⟫_ℝ := by
      rw [← sum_filter_eq_sum_force A (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z))
        (fun z hz => hμ₀ _ (Finset.inr_mem_disjSum.mpr hz)) v, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [row_inr, mul_neg]
    rw [hU, hT] at h1
    exact add_neg_eq_zero.mp h1
  -- so they have the same force at every point: test with the difference of the forces
  have heq : ∀ x ∈ A, ∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y) =
      ∑ y ∈ A, symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y) := by
    obtain ⟨F, hF⟩ : ∃ F : ℝ² → ℝ², ∀ x, F x =
        ∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y) -
          ∑ y ∈ A, symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y) :=
      ⟨_, fun _ => rfl⟩
    have h0 : ∑ x ∈ A, ⟪F x, F x⟫_ℝ = 0 := by
      have h1 : ∀ x ∈ A, ⟪F x, F x⟫_ℝ =
          ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), F x⟫_ℝ -
            ⟪∑ y ∈ A, symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y),
              F x⟫_ℝ := by
        intro x _
        rw [← inner_sub_left, ← hF x]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hforce F, sub_self]
    intro x hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => real_inner_self_nonneg)).mp h0 x hx
    have h3 : F x = 0 := inner_self_eq_zero.mp h2
    rw [hF x] at h3
    exact sub_eq_zero.mp h3
  exact ⟨symWeight 1 (fun z => μ₀ (Sum.inl z)),
    symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)),
    fun x y => symWeight_nonneg _ _ x y, fun x y => symWeight_nonneg _ _ x y,
    fun x y => symWeight_comm _ _ x y, fun x y => symWeight_comm _ _ x y,
    fun x y h => symWeight_of_ne h, fun x y h => symWeight_of_ne h,
    fun x hx y hy h => symWeight_pos h
      (hμ₀ _ (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx, hy, h⟩))),
    fun x hx y hy h => symWeight_pos h
      (hμ₀ _ (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx, hy, h⟩))),
    heq⟩

end E99.PointwiseStress

namespace E99.SkeletonMain

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.Skeleton

-- SRC/SkeletonChain/SkeletonMain.lean, lines 66–68.
theorem hasPointwiseStress_of_isContactMinimal_w57Active {n : ℕ} {A : Finset ℝ²}
    (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) : HasPointwiseStress A :=
  E99.PointwiseStress.hasPointwiseStress_w57Active hA (E99.SkeletonGlue.secondOrderExtension_w57Active hA hn)

-- SRC/SkeletonChain/SkeletonMain.lean, lines 73–77.
theorem skeleton_rowCount_w57Active {n : ℕ} {A : Finset ℝ²} (hA : W57.Active.IsMinimal n A) (hn : 3 ≤ n) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  E99.SkeletonGlue.skeleton_rowCount_of_pointwiseStress_w57Active hA hn
    (hasPointwiseStress_of_isContactMinimal_w57Active hA hn)

end E99.SkeletonMain

namespace W57.LocalRows

open Set Metric EuclideanGeometry
open E99.ContactMinimal E99.Skeleton

/-- Every triangle-free global optimizer admits an active-set-dominated
optimizer on which the skeleton row inequality holds. -/
theorem exists_dominated_row_count {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    ∃ B : Finset ℝ², W57.Active.Dominates A B ∧ W57.Active.IsMinimal n B ∧
      2 * (skeleton B).card ≤
        (Erdos99.unitEdges (skeleton B)).card + (Erdos99.diamPairs (skeleton B)).card + 2 := by
  obtain ⟨B, hAB, hB⟩ := W57.Active.exists_minimal hA
  exact ⟨B, hAB, hB, E99.SkeletonMain.skeleton_rowCount_w57Active hB hn⟩

#print axioms E99.SkeletonMain.skeleton_rowCount_w57Active
#print axioms exists_dominated_row_count
end W57.LocalRows

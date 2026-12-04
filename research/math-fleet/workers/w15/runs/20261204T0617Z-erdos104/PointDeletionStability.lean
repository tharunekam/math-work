import FormalConjectures.ErdosProblems.«104»

/-!
# Deleting arbitrary points from a planar unit-circle configuration

For Q contained in P, each radius-one circle that ceases to have three contacts
contains a removed point. Every point of P lies on at most |P|-1 circles that
have three or more contacts in P. Consequently deleting k points can decrease
`Erdos104.unitCircleCount` by at most k(|P|-1). This transfers a little-o(n²)
count for a supported subset to a configuration with o(n) outliers.

The center finiteness and incidence star estimates are adapted from @ehsanmok,
`proofs/Erdos104.erdos_104.R2.H1.lean`, blob
`49f1723dc78cb946cc85936519b2b6686a3f7ecb` at open-math-agents commit
`618a8ba165fb9d0097808c5bf546444d1790f289`. The imported formal-conjectures
module is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The exact sphere-count bridge, arbitrary-subset charge, and asymptotic transfer
are the w15 deductions. The support subset must supply its own small count.
-/

open EuclideanGeometry Filter Asymptotics
open scoped Classical EuclideanGeometry BigOperators

namespace Erdos104Deletion

theorem three_centres {p q c1 c2 c : ℝ²} (hpq : p ≠ q) (h12 : c1 ≠ c2)
    (hp1 : dist p c1 = 1) (hq1 : dist q c1 = 1) (hp2 : dist p c2 = 1) (hq2 : dist q c2 = 1)
    (hp : dist p c = 1) (hq : dist q c = 1) : c = c1 ∨ c = c2 := by
  have hd : Module.finrank ℝ ℝ² = 2 := by simp
  exact eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd (r₁ := 1) (r₂ := 1) hpq h12
    (by rw [dist_comm]; exact hp1) (by rw [dist_comm]; exact hp2) (by rw [dist_comm]; exact hp)
    (by rw [dist_comm]; exact hq1) (by rw [dist_comm]; exact hq2) (by rw [dist_comm]; exact hq)

theorem pair_finite {p q : ℝ²} (hpq : p ≠ q) :
    {c : ℝ² | dist p c = 1 ∧ dist q c = 1}.Finite := by
  by_contra hinf
  have hnt := (Set.not_finite.mp hinf).nontrivial
  obtain ⟨c1, hc1, c2, hc2, h12⟩ := hnt
  obtain ⟨c, hc, hcn⟩ := ((Set.not_finite.mp hinf).sdiff (Set.toFinite {c1, c2})).nonempty
  rcases three_centres hpq h12 hc1.1 hc1.2 hc2.1 hc2.2 hc.1 hc.2 with h | h
  · exact hcn (by simp [h])
  · exact hcn (by simp [h])

theorem centres_finite (P : Finset ℝ²) :
    {c : ℝ² | 3 ≤ (P.filter (fun p => dist p c = 1)).card}.Finite := by
  apply Set.Finite.subset (Set.Finite.biUnion (P.offDiag.finite_toSet)
    (fun x hx => pair_finite (Finset.mem_offDiag.mp hx).2.2))
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter (fun p => dist p c = 1)).card)
  simp only [Finset.mem_filter] at ha hb
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_offDiag]
  exact ⟨(a, b), ⟨ha.1, hb.1, hab⟩, ha.2, hb.2⟩

/-- The finite set of all centers of unit circles with at least three P-points. -/
noncomputable def richCenters (P : Finset ℝ²) : Finset ℝ² :=
  (centres_finite P).toFinset

theorem mem_richCenters {P : Finset ℝ²} {c : ℝ²} :
    c ∈ richCenters P ↔ 3 ≤ (P.filter fun p => dist p c = 1).card :=
  (centres_finite P).mem_toFinset

/-- A radius-one sphere is determined by its center, preserving the contact count. -/
theorem unitCircleCount_eq_richCenters_card (P : Finset ℝ²) :
    Erdos104.unitCircleCount P = (richCenters P).card := by
  let mk : ℝ² → Sphere ℝ² := fun c => ⟨c, 1⟩
  have hinj : Function.Injective mk := fun _ _ h => congrArg Sphere.center h
  have hcontacts (s : Sphere ℝ²) (hr : s.radius = 1) :
      {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = (P.filter fun p => dist p s.center = 1).card := by
    have heq : {p ∈ (P : Set ℝ²) | p ∈ s} =
        (↑(P.filter (fun p => dist p s.center = 1)) : Set ℝ²) := by
      ext p
      simp [mem_sphere, hr]
    rw [heq, Set.ncard_coe_finset]
  have himage : {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} = mk '' (↑(richCenters P) : Set ℝ²) := by
    ext s
    constructor
    · rintro ⟨hr, h3⟩
      refine ⟨s.center, mem_richCenters.mpr ?_, Sphere.ext rfl hr.symm⟩
      rwa [← hcontacts s hr]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [hcontacts (mk c) rfl]
      exact mem_richCenters.mp hc
  unfold Erdos104.unitCircleCount
  rw [himage, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- The canonical pair cap applies to the concrete finite rich-center set. -/
theorem pair_cap (P : Finset ℝ²) (p1 p2 : ℝ²) (hne : p1 ≠ p2) :
    ((richCenters P).filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
  simp only [Finset.mem_filter] at ha hb hc
  rcases three_centres hne hab ha.2.1 ha.2.2 hb.2.1 hb.2.2 hc.2.1 hc.2.2 with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- A point lies on at most |P|-1 distinct P-rich unit circles. -/
theorem point_star_cap (P : Finset ℝ²) (p : ℝ²) (hp : p ∈ P) :
    ((richCenters P).filter (fun c => dist p c = 1)).card ≤ P.card - 1 := by
  let C := richCenters P
  change (C.filter (fun c => dist p c = 1)).card ≤ P.card - 1
  have hpair : ∀ p1 p2 : ℝ², p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 := pair_cap P
  have hmemC (c : ℝ²) : c ∈ C ↔ 3 ≤ (P.filter (fun q => dist q c = 1)).card :=
    mem_richCenters
  have hsum : ∑ q ∈ P.erase p, (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card
      = ∑ c ∈ C, ((P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hle : ∑ q ∈ P.erase p, (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card
      ≤ (P.erase p).card * 2 := by
    have := Finset.sum_le_card_nsmul (P.erase p)
      (fun q => (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card) 2
      (fun q hq => hpair p q (Finset.ne_of_mem_erase hq).symm)
    simpa [smul_eq_mul] using this
  have hge : (C.filter (fun c => dist p c = 1)).card * 2 ≤
      ∑ c ∈ C, ((P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro c hc
    split_ifs with hpc
    · have h3 := (hmemC c).mp hc
      have heq : (P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)
          = (P.filter (fun q => dist q c = 1)).erase p := by
        ext q; simp [hpc, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (by simp [hp, hpc])]
      omega
    · simp
  rw [Finset.card_erase_of_mem hp] at hle
  omega

/-- Removing k points from P destroys at most k(|P|-1) qualifying unit circles. -/
theorem unitCircleCount_le_of_subset (P Q : Finset ℝ²) (hQP : Q ⊆ P) :
    Erdos104.unitCircleCount P ≤
      Erdos104.unitCircleCount Q + (P \ Q).card * (P.card - 1) := by
  let lost := P \ Q
  let star : ℝ² → Finset ℝ² := fun p => (richCenters P).filter fun c => dist p c = 1
  have hcover : richCenters P ⊆ richCenters Q ∪ lost.biUnion star := by
    intro c hc
    by_cases hex : ∃ p ∈ lost, dist p c = 1
    · obtain ⟨p, hp, hpc⟩ := hex
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_filter.mpr ⟨hc, hpc⟩⟩))
    · apply Finset.mem_union.mpr
      apply Or.inl
      apply mem_richCenters.mpr
      have heq : P.filter (fun p => dist p c = 1) = Q.filter (fun p => dist p c = 1) := by
        refine Finset.Subset.antisymm ?_ (Finset.filter_subset_filter _ hQP)
        intro p hp
        obtain ⟨hpP, hpc⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨?_, hpc⟩
        by_contra hpQ
        exact hex ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩, hpc⟩
      rw [← heq]
      exact mem_richCenters.mp hc
  have hbudget : (lost.biUnion star).card ≤ lost.card * (P.card - 1) := by
    calc
      (lost.biUnion star).card ≤ ∑ p ∈ lost, (star p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ lost, (P.card - 1) := Finset.sum_le_sum
        fun p hp => point_star_cap P p (Finset.mem_sdiff.mp hp).1
      _ = lost.card * (P.card - 1) := by simp
  rw [unitCircleCount_eq_richCenters_card P, unitCircleCount_eq_richCenters_card Q]
  calc
    (richCenters P).card ≤ (richCenters Q ∪ lost.biUnion star).card := Finset.card_le_card hcover
    _ ≤ (richCenters Q).card + (lost.biUnion star).card := Finset.card_union_le _ _
    _ ≤ (richCenters Q).card + (P \ Q).card * (P.card - 1) := Nat.add_le_add_left hbudget _

/-- A subquadratic count on a supported subset persists after adding o(n)
arbitrary planar points. Both hypotheses are expressed on the original index n. -/
theorem unitCircleCount_isLittleO_sq_of_subset (P Q : ℕ → Finset ℝ²)
    (hcard : ∀ n, (P n).card = n) (hQP : ∀ n, Q n ⊆ P n)
    (hsupport : (fun n : ℕ => (Erdos104.unitCircleCount (Q n) : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2))
    (houtliers : (fun n : ℕ => ((P n \ Q n).card : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n : ℕ => (Erdos104.unitCircleCount (P n) : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hsupport.bound (half_pos hε), houtliers.bound (half_pos hε)] with n hs ho
  change ‖(Erdos104.unitCircleCount (P n) : ℝ)‖ ≤ ε * ‖(n : ℝ) ^ 2‖
  change ‖(Erdos104.unitCircleCount (Q n) : ℝ)‖ ≤ ε / 2 * ‖(n : ℝ) ^ 2‖ at hs
  change ‖((P n \ Q n).card : ℝ)‖ ≤ ε / 2 * ‖(n : ℝ)‖ at ho
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (Erdos104.unitCircleCount (P n))),
    Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (Erdos104.unitCircleCount (Q n))),
    Real.norm_of_nonneg (sq_nonneg (n : ℝ))] at hs
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (P n \ Q n).card),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] at ho
  have hnat := unitCircleCount_le_of_subset (P n) (Q n) (hQP n)
  rw [hcard n] at hnat
  have hnat' : Erdos104.unitCircleCount (P n) ≤
      Erdos104.unitCircleCount (Q n) + (P n \ Q n).card * n :=
    hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le n 1)) _)
  have hreal : (Erdos104.unitCircleCount (P n) : ℝ) ≤
      (Erdos104.unitCircleCount (Q n) : ℝ) + ((P n \ Q n).card : ℝ) * (n : ℝ) := by
    exact_mod_cast hnat'
  have hout := mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith only [hreal, hs, hout]

end Erdos104Deletion

#print axioms Erdos104Deletion.unitCircleCount_eq_richCenters_card
#print axioms Erdos104Deletion.point_star_cap
#print axioms Erdos104Deletion.unitCircleCount_le_of_subset
#print axioms Erdos104Deletion.unitCircleCount_isLittleO_sq_of_subset

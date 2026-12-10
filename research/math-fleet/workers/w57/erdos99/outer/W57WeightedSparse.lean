import W57SparseSitesTwo

open Set Metric EuclideanGeometry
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

import Mathlib

/-! A global approximation obstruction for minimum-diameter packings:
keep one designated unit edge and open all other contacts by a uniform margin.
The argument uses only normed-space triangle inequalities. -/
namespace W57.AnchoredDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def center (p q : E) : E := (1/2 : ℝ) • (p+q)

noncomputable def base (p q x : E) : E := by
  classical
  exact if x = p ∨ x = q then x else center p q

noncomputable def move (p q : E) (s : ℝ) (x : E) : E :=
  (1+s) • x - s • base p q x

theorem fixed {p q x : E} (s : ℝ) (hx : x = p ∨ x = q) : move p q s x = x := by
  classical
  simp only [move,base,if_pos hx]
  module

private theorem center_distance (p q : E) :
    dist p (center p q) = dist p q / 2 ∧ dist q (center p q) = dist p q / 2 := by
  have ha : p-center p q = (1/2 : ℝ) • (p-q) := by unfold center; module
  have hb : q-center p q = (1/2 : ℝ) • (q-p) := by unfold center; module
  constructor
  · rw [dist_eq_norm, ha, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      ← dist_eq_norm]
    ring
  · rw [dist_eq_norm, hb, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      ← dist_eq_norm, dist_comm q p]
    ring

private theorem base_radius {p q : E} (hu : dist p q = 1) (x : E) :
    dist (base p q x) (center p q) ≤ 1/2 := by
  classical
  by_cases hx : x = p ∨ x = q
  · simp only [base, if_pos hx]
    rcases hx with rfl | rfl
    · rw [(center_distance _ _).1,hu]
    · rw [(center_distance _ _).2,hu]
  · simp [base,hx]

private theorem base_diameter {p q : E} (hu : dist p q = 1) (x y : E) :
    dist (base p q x) (base p q y) ≤ 1 := by
  have ha := base_radius hu x
  have hb := base_radius hu y
  rw [dist_comm (base p q y) (center p q)] at hb
  exact (dist_triangle _ (center p q) _).trans (by linarith only [ha,hb])

private theorem base_half {p q x y : E} (hu : dist p q = 1)
    (hx : ¬(x=p ∨ x=q) ∨ ¬(y=p ∨ y=q)) :
    dist (base p q x) (base p q y) ≤ 1/2 := by
  classical
  rcases hx with h | h
  · rw [show base p q x = center p q by simp [base,h],dist_comm]
    exact base_radius hu y
  · rw [show base p q y = center p q by simp [base,h]]
    exact base_radius hu x

/-- A two-sided distortion estimate before taking a diameter. -/
theorem pair_bounds (p q x y : E) {s : ℝ} (hs : 0 ≤ s) :
    (1+s)*dist x y - s*dist (base p q x) (base p q y) ≤ dist (move p q s x) (move p q s y) ∧
    dist (move p q s x) (move p q s y) ≤ (1+s)*dist x y + s*dist (base p q x) (base p q y) := by
  let a := (1+s) • (x-y)
  let b := s • (base p q x - base p q y)
  have hab : move p q s x - move p q s y = a-b := by dsimp [move,a,b]; module
  have ha : ‖a‖ = (1+s)*dist x y := by
    rw [show a = (1+s) • (x-y) by rfl, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ 1+s by linarith), ← dist_eq_norm]
  have hb : ‖b‖ = s*dist (base p q x) (base p q y) := by
    rw [show b = s • (base p q x - base p q y) by rfl,norm_smul,Real.norm_of_nonneg hs,← dist_eq_norm]
  have he : dist (move p q s x) (move p q s y) = ‖a-b‖ := by rw [dist_eq_norm,hab]
  have hlo : ‖a‖ ≤ ‖a-b‖+‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a-b) b
  have hhi := norm_sub_le a b
  rw [ha,hb] at hlo hhi
  rw [he]
  exact ⟨by linarith only [hlo], hhi⟩

/-- All distances of separated sites increase weakly; a pair with a
nonanchor endpoint gains at least s/2. -/
theorem contact_slack {p q x y : E} {s : ℝ} (hu : dist p q = 1) (hs : 0 ≤ s)
    (hd : 1 ≤ dist x y) :
    dist x y ≤ dist (move p q s x) (move p q s y) ∧
    ((¬(x=p ∨ x=q) ∨ ¬(y=p ∨ y=q)) →
      dist x y + s/2 ≤ dist (move p q s x) (move p q s y)) := by
  have h := (pair_bounds p q x y hs).1
  have hsd := mul_le_mul_of_nonneg_left hd hs
  constructor
  · have hb := mul_le_mul_of_nonneg_left (base_diameter hu x y) hs
    nlinarith only [h,hsd,hb]
  · intro ha
    have hb := mul_le_mul_of_nonneg_left (base_half hu ha) hs
    nlinarith only [h,hsd,hb]

/-- Every normalized finite configuration can be approximated at the same
cardinality by one having precisely the prescribed unit edge. -/
theorem arbitrarily_close (A : Finset E) {p q : E} (hp : p ∈ A) (hq : q ∈ A)
    (hu : dist p q = 1) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset E, B.card = A.card ∧ p ∈ B ∧ q ∈ B ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, dist x y = 1 ↔ (x=p ∧ y=q) ∨ (x=q ∧ y=p)) ∧
      Metric.diam (A : Set E) ≤ Metric.diam (B : Set E) ∧
      Metric.diam (B : Set E) < Metric.diam (A : Set E) + ε := by
  classical
  let D := Metric.diam (A : Set E)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let s := ε / (2*(D+1))
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : s*(D+1) = ε/2 := by
    dsimp only [s]
    have hn : D+1 ≠ 0 := by linarith
    field_simp [hn] <;> ring
  let f := move p q s
  let B := A.image f
  have hpfix : f p = p := fixed s (Or.inl rfl)
  have hqfix : f q = q := fixed s (Or.inr rfl)
  have hmono (x) (hx : x ∈ A) (y) (hy : y ∈ A) : dist x y ≤ dist (f x) (f y) := by
    by_cases e : x=y
    · simp [e]
    · exact (contact_slack hu hs.le (hsep x hx y hy e)).1
  have hinj : Set.InjOn f (A : Set E) := by
    intro x hx y hy he
    apply dist_le_zero.mp
    simpa only [he,dist_self] using hmono x hx y hy
  have hlower : D ≤ Metric.diam (B : Set E) := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro x hx y hy
    exact (hmono x hx y hy).trans (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
      (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy))
  have hupper : Metric.diam (B : Set E) ≤ D+ε/2 := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have hd : dist a b ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
    have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+s by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (base_diameter hu a b) hs.le
    have he := (pair_bounds p q a b hs.le).2
    change dist (move p q s a) (move p q s b) ≤ D+ε/2
    nlinarith only [h₁,h₂,he,ht]
  refine ⟨B,Finset.card_image_of_injOn hinj,?_,?_,?_,?_,hlower,hupper.trans_lt (by linarith)⟩
  · exact Finset.mem_image.mpr ⟨p,hp,hpfix⟩
  · exact Finset.mem_image.mpr ⟨q,hq,hqfix⟩
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (hsep a ha b hb (fun e => hne (congrArg f e))).trans (hmono a ha b hb)
  · intro x hx y hy
    constructor
    · intro hunit
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      have hne : a ≠ b := by
        intro he
        rw [he, dist_self] at hunit
        norm_num at hunit
      have h₀ := hsep a ha b hb hne
      have hboth : (a=p ∨ a=q) ∧ (b=p ∨ b=q) := by
        by_contra! h
        have hbad : ¬(a=p ∨ a=q) ∨ ¬(b=p ∨ b=q) := by tauto
        have hstrict := (contact_slack hu hs.le h₀).2 hbad
        change dist a b + s/2 ≤ dist (f a) (f b) at hstrict
        linarith only [hstrict,hunit,hs,h₀]
      rcases hboth with ⟨ha',hb'⟩
      rcases ha' with hap | haq <;> rcases hb' with hbp | hbq
      · exact (hne (hap.trans hbp.symm)).elim
      · exact Or.inl ⟨(congrArg f hap).trans hpfix,(congrArg f hbq).trans hqfix⟩
      · exact Or.inr ⟨(congrArg f haq).trans hqfix,(congrArg f hbp).trans hpfix⟩
      · exact (hne (haq.trans hbq.symm)).elim
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hu
      · exact (dist_comm _ _).trans hu

#print axioms arbitrarily_close

end W57.AnchoredDilation

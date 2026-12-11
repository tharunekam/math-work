import Mathlib

namespace W57.ParallelCut

/-- A failed directed reachability supplies a nonconstant binary potential
which is nonincreasing along all directed arcs. No finiteness is needed. -/
theorem potential_of_not_reaches {ι : Type*} (R : ι → ι → Prop)
    (a b : ι) (hab : ¬ Relation.ReflTransGen R a b) :
    ∃ f : ι → ℝ, f a = 0 ∧ f b = 1 ∧
      (∀ i, f i = 0 ∨ f i = 1) ∧
      (∀ i j, R i j → f j ≤ f i) := by
  classical
  let f : ι → ℝ := fun i => if Relation.ReflTransGen R a i then 0 else 1
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact if_pos Relation.ReflTransGen.refl
  · exact if_neg hab
  · intro i
    by_cases hi : Relation.ReflTransGen R a i <;> simp [f, hi]
  · intro i j h
    by_cases hi : Relation.ReflTransGen R a i
    · have hj : Relation.ReflTransGen R a j := hi.tail h
      simp [f, hi, hj]
    · by_cases hj : Relation.ReflTransGen R a j <;> simp [f, hi, hj]

/-- The order constraints propagate along every directed walk. -/
theorem reaches_le_of_antitone {ι : Type*} (R : ι → ι → Prop)
    (f : ι → ℝ) (hf : ∀ i j, R i j → f j ≤ f i)
    {a b : ι} (h : Relation.ReflTransGen R a b) :
    f b ≤ f a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (hf _ _ hstep) ih

/-- A graph whose directed constraints force all real potentials to be
constant has directed reachability between every ordered pair. -/
theorem reaches_of_constant_potentials {ι : Type*} (R : ι → ι → Prop)
    (h : ∀ f : ι → ℝ, (∀ i j, R i j → f j ≤ f i) →
      ∀ i j, f i = f j) :
    ∀ a b, Relation.ReflTransGen R a b := by
  intro a b
  by_contra hab
  obtain ⟨f, ha, hb, _, hf⟩ := potential_of_not_reaches R a b hab
  have he := h f hf a b
  rw [ha, hb] at he
  norm_num at he

/-- Diameter arc inequalities imply strict inward first-order displacement
whenever the two block potentials differ. An axial edge is represented
by equality, equivalently by the two directed arcs. -/
theorem diameter_direction (p q w : ℝ)
    (hpos : 0 < w → q ≤ p) (hneg : w < 0 → p ≤ q)
    (hzero : w = 0 → p = q) (hne : p ≠ q) :
    w * (q-p) < 0 := by
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hpq : p < q := lt_of_le_of_ne (hneg hw) hne
    exact mul_neg_of_neg_of_pos hw (sub_pos.mpr hpq)
  · exact False.elim (hne (hzero hw))
  · have hqp : q < p := lt_of_le_of_ne (hpos hw) (Ne.symm hne)
    exact mul_neg_of_pos_of_neg hw (sub_neg.mpr hqp)

/-- Translating a pair of different blocks tangentially creates strict
unit-contact slack, without a longitudinal second-order correction. -/
theorem contact_gain (x t : ℝ) (hx : x ≠ 0) (ht : 0 < t) :
    1 < 1 + t^2*x^2 := by
  have h : 0 < t^2*x^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hx)
  linarith

theorem strict_linear_quadratic (w x t : ℝ)
    (hw : w*x < 0) (ht : 0 < t)
    (hsmall : t*x^2 < -2*(w*x)) :
    2*t*w*x+t^2*x^2 < 0 := by
  have hm := mul_lt_mul_of_pos_left hsmall ht
  nlinarith

/-- One strictly positive step bound works for all finitely many changed
diameter pairs; unchanged pairs are excluded from the strict inequality. -/
theorem finite_common_step {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (h : ∀ i ∈ s, x i ≠ 0 → w i*x i < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, ∀ t : ℝ, 0 < t → t < δ →
      x i ≠ 0 → 2*t*w i*x i+t^2*(x i)^2 < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hstep⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    by_cases hx : x a = 0
    · refine ⟨δ, hδ, ?_⟩
      intro i hi t ht hlt hxi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact False.elim (hxi hx)
      · exact hstep i his t ht hlt hxi
    · have hw := h a (Finset.mem_insert_self a s) hx
      have hsq : 0 < (x a)^2 := sq_pos_of_ne_zero hx
      let T : ℝ := -2*(w a*x a)/(x a)^2
      have hT : 0 < T := div_pos (by linarith) hsq
      refine ⟨min δ T, lt_min_iff.mpr ⟨hδ, hT⟩, ?_⟩
      intro i hi t ht hlt hxi
      rcases Finset.mem_insert.mp hi with rfl | his
      · apply strict_linear_quadratic _ _ _ hw ht
        exact (lt_div_iff₀ hsq).mp (lt_of_lt_of_le hlt (min_le_right _ _))
      · exact hstep i his t ht (lt_of_lt_of_le hlt (min_le_left _ _)) hxi

end W57.ParallelCut

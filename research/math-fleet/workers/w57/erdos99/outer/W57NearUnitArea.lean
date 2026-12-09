import W57NearUnitLens

open MeasureTheory Set
open scoped Interval BigOperators ENNReal

namespace W57.NearUnitLens

/-- Exact area of the unit-distance lens, from its common-chord integral. -/
theorem lens_one : lens 1 = unitLens := by
  have hr : 0 ≤ 2*radius := by unfold radius; positivity
  have hr2 : (2*radius)^2 = 4/3 := by
    unfold radius
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have ha : 2*radius*Real.cos (Real.pi/6) = 1 := by
    rw [Real.cos_pi_div_six]
    unfold radius
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hch : Continuous chord := by unfold chord; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := Real.pi/6) (b := 0)
    (f := fun t : ℝ => (2*radius)*Real.cos t)
    (f' := fun t : ℝ => (2*radius)*(-Real.sin t)) (g := chord)
    (fun x _ => (Real.hasDerivAt_cos x).const_mul _) (by fun_prop) hch
  have heq : (∫ x in Real.pi/6..0, chord (2*radius*Real.cos x)*(2*radius*(-Real.sin x))) =
      ∫ x in Real.pi/6..0, (-4/3 : ℝ)*(Real.sin x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_comm, uIcc_of_le (by positivity : 0 ≤ Real.pi/6)] at hx
    have hsin : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos])
    have hrad : 4/3-(2*radius*Real.cos x)^2 = (2*radius*Real.sin x)^2 := by
      calc
        _ = 4/3-(2*radius)^2*(Real.cos x)^2 := by ring
        _ = (2*radius)^2*(Real.sin x)^2 := by
          rw [hr2]
          nlinarith only [Real.sin_sq_add_cos_sq x]
        _ = _ := by ring
    change Real.sqrt (4/3-(2*radius*Real.cos x)^2)*(2*radius*(-Real.sin x)) =
      (-4/3 : ℝ)*(Real.sin x)^2
    rw [hrad,Real.sqrt_sq (mul_nonneg hr hsin)]
    calc
      _ = -(2*radius)^2*(Real.sin x)^2 := by ring
      _ = _ := by rw [hr2]; ring
  change (∫ x in Real.pi/6..0, chord (2*radius*Real.cos x)*(2*radius*(-Real.sin x))) =
      ∫ u in (2*radius*Real.cos (Real.pi/6))..(2*radius*Real.cos 0), chord u at hsub
  rw [ha,Real.cos_zero,mul_one] at hsub
  change (∫ x in (1:ℝ)..2*radius, chord x) = _
  rw [← hsub,heq,intervalIntegral.integral_const_mul,integral_sin_sq,
    Real.sin_zero,Real.cos_zero,Real.sin_pi_div_six,Real.cos_pi_div_six]
  unfold unitLens
  ring

/-- Two-term Bonferroni inequality, with each pair indexed by its larger endpoint. -/
theorem finite_bonferroni {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (B : ℕ → Set α) (hm : ∀ i, MeasurableSet (B i)) (hf : ∀ i, μ (B i) ≠ ⊤) (n : ℕ) :
    (∑ j ∈ Finset.range n, μ.real (B j)) -
      (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, μ.real (B i ∩ B j)) ≤
      μ.real (⋃ i ∈ Finset.range n, B i) := by
  let U (m : ℕ) := ⋃ i ∈ Finset.range m, B i
  have hU (m : ℕ) : U (m+1) = U m ∪ B m := by
    dsimp [U]
    rw [Finset.range_add_one]
    ext x
    simp [or_comm]
  have hfinite (m : ℕ) : μ (U m) ≠ ⊤ := by
    induction m with
    | zero => simp [U]
    | succ m ih =>
      rw [hU]
      exact ne_of_lt ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ih,lt_top_iff_ne_top.mpr (hf m)⟩))
  change _ ≤ μ.real (U n)
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [hU,Finset.sum_range_succ,Finset.sum_range_succ]
    have hsum := measureReal_union_add_inter (μ := μ) (s := U n) (hm n) (hfinite n) (hf n)
    have hinter : U n ∩ B n = ⋃ i ∈ Finset.range n, B i ∩ B n := by
      ext x
      simp only [U,Set.mem_inter_iff,Set.mem_iUnion]
      aesop
    have hle := measureReal_biUnion_finset_le (μ := μ) (Finset.range n) (fun i => B i ∩ B n)
    rw [← hinter] at hle
    linarith only [ih,hsum,hle]

/-- A real-valued indicator for a yes/no test. -/
noncomputable def mark (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable _) 1 0

/-- Number of unordered index pairs with the indicated property. -/
noncomputable def pairCount (n : ℕ) (p : ℕ → ℕ → Prop) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, mark (p i j)

/-- Bound the subtracted overlaps of all pairs, giving the full area-to-edge ledger.
`meets` marks positive-area intersections and `short` marks the short edges. -/
theorem area_of_pair_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (B : ℕ → Set α) (hm : ∀ i, MeasurableSet (B i)) (hf : ∀ i, μ (B i) ≠ ⊤)
    (n : ℕ) (short meets : ℕ → ℕ → Prop) (δ : ℝ)
    (hdisk : ∀ i < n, μ.real (B i) = Real.pi/3)
    (hplan : pairCount n meets ≤ 3*(n:ℝ))
    (hfar : 0 ≤ unitLens-lensDrop δ)
    (hw : ∀ j < n, ∀ i < j, μ.real (B i ∩ B j) ≤
      mark (meets i j)*(unitLens-lensDrop δ) + mark (short i j)*lensDrop δ) :
    (n:ℝ)*Real.sqrt 3/2 + (3*(n:ℝ)-pairCount n short)*lensDrop δ ≤
      μ.real (⋃ i ∈ Finset.range n, B i) := by
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range n) =>
    Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) =>
      hw j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul] at hsum
  change _ ≤ pairCount n meets * (unitLens - lensDrop δ) +
    pairCount n short * lensDrop δ at hsum
  have hdisks : (∑ i ∈ Finset.range n, μ.real (B i)) = (n:ℝ)*(Real.pi/3) := by
    calc
      _ = ∑ _i ∈ Finset.range n, Real.pi/3 :=
        Finset.sum_congr rfl (fun i hi => hdisk i (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hb := finite_bonferroni μ B hm hf n
  rw [hdisks] at hb
  have hm' := mul_le_mul_of_nonneg_right hplan hfar
  have hbase := congrArg (fun a : ℝ => (n:ℝ)*a) baseline
  nlinarith only [hb,hsum,hm',hbase]

#print axioms lens_one
#print axioms finite_bonferroni
#print axioms area_of_pair_bounds

end W57.NearUnitLens

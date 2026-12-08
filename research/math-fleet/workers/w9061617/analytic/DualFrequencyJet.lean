import ShiftedDualDerivatives

namespace Fleet687.ClassicalPairs
open Filter Set Topology

/-- The true jets of the inverse stationary phase, at positive frequency.
The uniformly bounded weights are positive even as the primal shift tends to zero. -/
noncomputable def legendreJet (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => shiftedLegendre h
  | 1 => fun v ↦ -stationaryX h v
  | m+2 => fun v ↦ (-1:ℝ)^m * dualWeight m (3/2) (1/2) (h^2) v

theorem legendreJet_derivative {h v : ℝ} (hh : 0 < h) (hv : 0 < v) (n : ℕ) :
    HasDerivAt (legendreJet h n) (legendreJet h (n+1) v) v := by
  cases n with
  | zero => exact shiftedLegendre_hasDerivAt hh hv
  | succ n =>
    cases n with
    | zero =>
      have d := (stationaryX_hasDerivAt (h:=h) hv).neg
      simpa [legendreJet,←curvature_weight hv] using d
    | succ m =>
      have d := ((dualWeight_hasDerivAt m (3/2) (1/2) (sq_nonneg h) hv).const_mul ((-1:ℝ)^m))
      convert d using 1 <;> simp only [legendreJet,pow_succ] <;> ring

theorem legendreJet_fifth_constants :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h v : ℝ, 0 < h → h ≤ 1 → 1/6 ≤ v → v ≤ 1 →
      |legendreJet h 4 v| ≤ C ∧ legendreJet h 5 v ≤ -c := by
  obtain ⟨_,C,_,hc,up⟩ := dualWeight_bounds 2 (by norm_num : (0:ℝ)<3/2) (by norm_num : (0:ℝ)<1/2)
  obtain ⟨c,_,cp,_,lo⟩ := dualWeight_bounds 3 (by norm_num : (0:ℝ)<3/2) (by norm_num : (0:ℝ)<1/2)
  refine ⟨c,C,cp,hc,?_⟩
  intro h v hh h1 left right
  have h2 : h^2 ≤ 1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr h1)]
  have upper := up (h^2) v (sq_nonneg h) h2 left right
  have lower := lo (h^2) v (sq_nonneg h) h2 left right
  have sign : 0 ≤ dualWeight 2 (3/2) (1/2) (h^2) v := by
    have hv : 0 < v := by linarith
    simp only [dualWeight]
    positivity
  constructor
  · simpa [legendreJet,abs_of_nonneg sign] using upper.2
  · simpa [legendreJet] using neg_le_neg lower.1

/-- Scaling and extending the dual jet keeps it continuous on the real line.
The cutoff is strictly below the least stationary frequency, namely 1/6. -/
noncomputable def dualJet (h U L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (U*L^k)*legendreJet h k (max (1/12) (L*x))

theorem dualJet_continuous {h : ℝ} (hh : 0 < h) (U L : ℝ) : Continuous (dualJet h U L 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have positive : 0 < max (1/12:ℝ) (L*x) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have input : ContinuousAt (fun z : ℝ ↦ max (1/12) (L*z)) x :=
    (continuous_const.max (continuous_const.mul continuous_id)).continuousAt
  exact continuousAt_const.mul ((legendreJet_derivative hh positive 0).continuousAt.comp x input)

theorem dualJet_derivative {h U L x : ℝ} (hh : 0 < h) (inside : 1/12 < L*x) (k : ℕ) :
    HasDerivAt (dualJet h U L k) (dualJet h U L (k+1) x) x := by
  have vpos : 0 < L*x := by linarith
  have inner := (hasDerivAt_id x).const_mul L
  have raw := ((legendreJet_derivative hh vpos k).comp x inner).const_mul (U*L^k)
  have same : dualJet h U L k =ᶠ[nhds x] (fun z ↦ (U*L^k)*legendreJet h k (L*z)) := by
    filter_upwards [inner.continuousAt (Ioi_mem_nhds inside)] with z hz
    simp [dualJet,max_eq_right (le_of_lt hz)]
  have extended := raw.congr_of_eventuallyEq same
  convert extended using 1 <;> simp only [dualJet,max_eq_right inside.le,pow_succ,id_eq] <;> ring

#print axioms legendreJet_fifth_constants
#print axioms dualJet_derivative
end Fleet687.ClassicalPairs

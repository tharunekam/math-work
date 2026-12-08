import FirstDerivativeIntegral
import FiniteFresnel

/-!
A stationary Fourier integral is one common finite Fresnel coefficient
times the stationary phase and curvature amplitude, with explicit
finite-interval remainder. The prescribed radius satisfies R = c*r,
where c² is the absolute scaled curvature at the stationary point.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory Topology

theorem stationary_interval_approx (f d dd : ℝ → ℝ) {a b z U r μ M c R s : ℝ}
    (hU : 0<U) (hr : 0<r) (hμ : 0<μ) (hM : 0 ≤ M) (hc : 0<c)
    (left : a ≤ z-r) (right : z+r ≤ b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (ddf : ∀ x ∈ Icc a b, HasDerivAt d (dd x) x)
    (cdd : ContinuousOn dd (Icc a b))
    (lower : ∀ x ∈ Icc a b, μ ≤ |dd x|)
    (sign : (∀ x ∈ Icc a b, 0 ≤ dd x) ∨ (∀ x ∈ Icc a b, dd x ≤ 0))
    (stationary : d z=0)
    (curv : U*iteratedDeriv 2 f z=s*c^2) (rad : R=c*r)
    (smooth : ∀ x ∈ Icc (z-r) (z+r), ContDiffAt ℝ 3 f x)
    (third : ∀ x ∈ Icc (z-r) (z+r), |iteratedDeriv 3 f x| ≤ M) :
    ‖(∫ x in a..b, cisPhase (U*f x)) -
      cisPhase (U*f z)*((c⁻¹:ℝ) • fresnelBlock s R)‖ ≤
        M*U*r^4/3+8/(U*(μ*r)) := by
  let E := fun x ↦ cisPhase (U*f x)
  let Q := fun x ↦ cisPhase (U*quadraticAt f z x)
  have zmem : z ∈ Icc a b := ⟨by linarith,by linarith⟩
  have stat : deriv f z=0 := (df z zmem).deriv.trans stationary
  have cf : Continuous cisPhase := by unfold cisPhase; fun_prop
  have ce : ContinuousOn E (Icc a b) :=
    cf.comp_continuousOn (continuousOn_const.mul (fun x hx ↦ (df x hx).continuousAt.continuousWithinAt))
  have cq : Continuous Q := by unfold Q quadraticAt cisPhase; fun_prop
  have integrable (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      IntervalIntegrable E volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact ce.mono (Icc_subset_Icc hu hv)
  have sep (x : ℝ) (hx : x ∈ Icc a b) : μ*|x-z| ≤ |d x| := by
    rcases le_total z x with ord | ord
    · have sub := Icc_subset_Icc zmem.1 hx.2
      have gap := stationary_derivative_separation d dd ord (fun t ht ↦ ddf t (sub ht))
        (fun t ht ↦ lower t (sub ht))
      simpa only [stationary,sub_zero,abs_of_nonneg (sub_nonneg.mpr ord)] using gap
    · have sub := Icc_subset_Icc hx.1 zmem.2
      have gap := stationary_derivative_separation d dd ord (fun t ht ↦ ddf t (sub ht))
        (fun t ht ↦ lower t (sub ht))
      rw [abs_of_nonpos (sub_nonpos.mpr ord), neg_sub]
      simpa only [stationary,zero_sub,abs_neg] using gap
  have tail (u v : ℝ) (hu : a ≤ u) (uv : u ≤ v) (hv : v ≤ b)
      (far : ∀ x ∈ Icc u v, r ≤ |x-z|) :
      ‖∫ x in u..v, E x‖ ≤ 4/(U*(μ*r)) := by
    have sub : uIcc u v ⊆ Icc a b := by rw [uIcc_of_le uv]; exact Icc_subset_Icc hu hv
    apply first_derivative_integral f d dd uv hU (mul_pos hμ hr)
      (fun x hx ↦ df x (sub hx)) (fun x hx ↦ ddf x (sub hx)) (cdd.mono sub)
    · intro x hx
      exact (mul_le_mul_of_nonneg_left (far x (by simpa [uIcc_of_le uv] using hx)) hμ.le).trans (sep x (sub hx))
    · exact sign.imp (fun pos x hx ↦ pos x (sub hx)) (fun neg x hx ↦ neg x (sub hx))
  have lt := tail a (z-r) le_rfl left (by linarith) (fun x hx ↦ by
    rw [abs_of_nonpos (by linarith [hx.2])]
    linarith [hx.2])
  have rt := tail (z+r) b (by linarith) right le_rfl (fun x hx ↦ by
    rw [abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.1])
  have quad (x : ℝ) : U*quadraticAt f z x = U*f z + s*(c*(x-z))^2/2 := by
    calc
      _ = U*f z + (U*iteratedDeriv 2 f z)*(x-z)^2/2 := by simp [quadraticAt,stat]; ring
      _ = _ := by rw [curv]; ring
  have qterm : (∫ x in z-r..z+r, Q x) = cisPhase (U*f z)*((c⁻¹:ℝ) • fresnelBlock s R) := by
    have eq : R/c=r := (div_eq_iff hc.ne').2 (by rw [rad]; ring)
    calc
      _ = ∫ x in z-r..z+r, cisPhase (U*f z+s*(c*(x-z))^2/2) := by
        apply intervalIntegral.integral_congr
        intro x _
        rw [show Q x=cisPhase (U*quadraticAt f z x) by rfl,quad]
      _ = _ := by simpa only [eq] using quadratic_rescale z (U*f z) s R hc
  have midI := integrable (z-r) (z+r) left (by linarith) right
  have core := local_quadratic_integral f hU.le hr.le hM smooth third
  change ‖∫ x in z-r..z+r, E x-Q x‖ ≤ _ at core
  rw [intervalIntegral.integral_sub midI (cq.intervalIntegrable _ _)] at core
  have join : (∫ x in a..b, E x) =
      (∫ x in a..z-r, E x)+(∫ x in z-r..z+r, E x)+(∫ x in z+r..b, E x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (integrable a (z-r) le_rfl left (by linarith)) midI,
      intervalIntegral.integral_add_adjacent_intervals (integrable a (z+r) le_rfl (by linarith) right)
        (integrable (z+r) b (by linarith) right le_rfl)]
  change ‖(∫ x in a..b, E x)-_‖ ≤ _
  rw [join,←qterm]
  have rearrange (l m r q : ℂ) : l+m+r-q = l+(m-q)+r := by abel
  rw [rearrange]
  refine (norm_add_le _ _).trans ?_
  have midnorm := norm_add_le (∫ x in a..z-r, E x) ((∫ x in z-r..z+r, E x)-(∫ x in z-r..z+r, Q x))
  linarith

#print axioms stationary_interval_approx
end Fleet687.ClassicalPairs

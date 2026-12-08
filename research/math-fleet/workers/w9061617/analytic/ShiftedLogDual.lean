import Mathlib

/-!
Exact stationary phase geometry for the first A difference of log. This
specialization removes the abstract regularization and inverse map from
the description of the B-dual. The Fourier remainder still needs a bound.
-/

namespace Fleet687.ClassicalPairs
open Filter Set Topology

noncomputable def shiftedLog (h x : ℝ) : ℝ := (Real.log x-Real.log (x+h))/h
noncomputable def stationaryX (h v : ℝ) : ℝ := (Real.sqrt (h^2+4/v)-h)/2
noncomputable def shiftedLegendre (h v : ℝ) : ℝ :=
  shiftedLog h (stationaryX h v) - v * stationaryX h v

theorem stationaryX_pos {h v : ℝ} (hh : 0 ≤ h) (hv : 0<v) : 0 < stationaryX h v := by
  have hd : 0 < h^2+4/v := by positivity
  have lt : h < Real.sqrt (h^2+4/v) := by
    by_contra! le
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) le 2
    rw [Real.sq_sqrt hd.le] at sq
    linarith [show 0 < 4/v by positivity]
  exact div_pos (sub_pos.mpr lt) (by norm_num)

theorem stationaryX_product {h v : ℝ} (hv : 0<v) :
    stationaryX h v*(stationaryX h v+h)=1/v := by
  have hd : 0 ≤ h^2+4/v := by positivity
  calc
    _ = ((Real.sqrt (h^2+4/v))^2-h^2)/4 := by unfold stationaryX; ring
    _ = _ := by rw [Real.sq_sqrt hd]; ring

theorem stationaryX_unique {h v x : ℝ} (hh : 0 ≤ h) (hv : 0<v) (hx : 0<x)
    (stationary : 1/(x*(x+h))=v) : x=stationaryX h v := by
  have pos : 0 < x*(x+h) := by positivity
  have mul := (div_eq_iff pos.ne').mp stationary
  have prod := stationaryX_product (h:=h) hv
  have inv := (eq_div_iff hv.ne').mp prod
  have same : x*(x+h)=stationaryX h v*(stationaryX h v+h) := by
    apply mul_left_cancel₀ hv.ne'
    nlinarith
  have zero : (x-stationaryX h v)*(x+stationaryX h v+h)=0 := by nlinarith
  have hp := stationaryX_pos hh hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (by positivity))

theorem shiftedLog_hasDerivAt {h x : ℝ} (hh : 0<h) (hx : 0<x) :
    HasDerivAt (shiftedLog h) (1/(x*(x+h))) x := by
  have hxh : 0 < x+h := by positivity
  have d := (Real.hasDerivAt_log hxh.ne').comp x ((hasDerivAt_id x).add_const h)
  have base := ((Real.hasDerivAt_log hx.ne').sub d).div_const h
  convert base using 1 <;> simp [shiftedLog, Function.comp_def] <;>
    field_simp [hh.ne',hx.ne',hxh.ne'] <;> ring

theorem stationaryX_hasDerivAt {h v : ℝ} (hv : 0<v) :
    HasDerivAt (stationaryX h) (-1/(v^2*Real.sqrt (h^2+4/v))) v := by
  have hd : 0 < h^2+4/v := by positivity
  have inside : HasDerivAt (fun w : ℝ ↦ h^2+4/w) (-4/v^2) v := by
    convert (((hasDerivAt_const v (4:ℝ)).div (hasDerivAt_id v) hv.ne').const_add (h^2)) using 1 <;>
      simp [id_eq] <;> ring
  have base := ((inside.sqrt hd.ne').sub_const h).div_const 2
  convert base using 1 <;> simp [stationaryX] <;>
    field_simp [hv.ne',(Real.sqrt_pos.2 hd).ne'] <;> ring

theorem shiftedLegendre_hasDerivAt {h v : ℝ} (hh : 0<h) (hv : 0<v) :
    HasDerivAt (shiftedLegendre h) (-stationaryX h v) v := by
  have hs := stationaryX_hasDerivAt (h:=h) hv
  have derivative := (shiftedLog_hasDerivAt hh (stationaryX_pos hh.le hv)).comp v hs
  have denom : 1/(stationaryX h v*(stationaryX h v+h))=v := by
    rw [stationaryX_product hv]
    field_simp [hv.ne']
  rw [denom] at derivative
  have base := derivative.sub ((hasDerivAt_id v).mul hs)
  convert base using 1 <;> simp [shiftedLegendre, Function.comp_def] <;> ring

theorem shiftedLegendre_curvature {h v : ℝ} (hh : 0<h) (hv : 0<v) :
    HasDerivAt (deriv (shiftedLegendre h)) (1/(v^2*Real.sqrt (h^2+4/v))) v := by
  have same : deriv (shiftedLegendre h) =ᶠ[nhds v] (fun w ↦ -stationaryX h w) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact (shiftedLegendre_hasDerivAt hh hw).deriv
  have result := (stationaryX_hasDerivAt (h:=h) hv).neg.congr_of_eventuallyEq same
  convert result using 1 <;> ring

#print axioms shiftedLegendre_curvature
end Fleet687.ClassicalPairs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Erdos77Rules

open Filter
open scoped Topology

/-- Least square width up to one extra vertex at perfect squares. -/
def rootWidth (k : ℕ) :=(2*k).sqrt+1

theorem rootWidth_room (k : ℕ) : 2*k≤rootWidth k*rootWidth k :=by
  exact (Nat.lt_succ_sqrt _).le


def labelEnvelope (k : ℕ) :=2*(k+rootWidth k)^(rootWidth k)

theorem rootWidth_real {k : ℕ} (hk : 1≤k) : (rootWidth k:ℝ)≤3*Real.sqrt (k:ℝ) :=by
  have a : (((2*k).sqrt:ℕ):ℝ)≤Real.sqrt (2*(k:ℝ)) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' (2*k))
  have b : Real.sqrt 2≤2:=(Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have c : 1≤Real.sqrt (k:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))] at a
  have d:=mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg (k:ℝ))
  unfold rootWidth
  push_cast
  linarith

/-- Subexponential size of the entire off-diagonal Ramsey/deletion
budget. This holds independently of the two seed graphs. -/
theorem envelope_log_sublinear :
    Tendsto (fun k : ℕ=>Real.log (labelEnvelope k:ℝ)/(k:ℝ)) atTop (𝓝 0) :=by
  have logs : Tendsto (fun k : ℕ=>Real.log (k:ℝ)/Real.sqrt (k:ℝ)) atTop (𝓝 0) :=by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
        (show Tendsto (fun k : ℕ=>(k:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
  have sizes : Tendsto (fun k : ℕ=>Real.sqrt (k:ℝ)) atTop atTop :=by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).comp (show Tendsto (fun k : ℕ=>(k:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
  have consts : Tendsto (fun k : ℕ=>Real.log 4/Real.sqrt (k:ℝ)) atTop (𝓝 0) :=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x:=Real.log 4)).mul (tendsto_inv_atTop_zero.comp sizes)
  have major : Tendsto (fun k : ℕ=>Real.log 2/(k:ℝ)+
      3*(Real.log 4/Real.sqrt k+Real.log k/Real.sqrt k)) atTop (𝓝 0) :=by
    simpa only [add_zero,mul_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
        ((tendsto_const_nhds (x:=(3:ℝ))).mul (consts.add logs))
  apply squeeze_zero' _ _ major
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have base : 1≤k+rootWidth k:=by omega
    have pos : 1≤labelEnvelope k:=by
      unfold labelEnvelope
      have h : 0<(k+rootWidth k)^(rootWidth k):=Nat.pow_pos (by omega)
      omega
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) (Nat.cast_nonneg k)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    let x:ℝ:=k
    let r:ℝ:=rootWidth k
    let s:=Real.sqrt x
    have x1 : 1≤x:=by exact_mod_cast hk
    have xp : 0<x:=by linarith
    have sp : 0<s:=Real.sqrt_pos_of_pos xp
    have ss : s*s=x:=Real.mul_self_sqrt xp.le
    have s1 : 1≤s:=Real.one_le_sqrt.mpr x1
    have sl : s≤x:=by nlinarith [mul_nonneg sp.le (sub_nonneg.mpr s1)]
    have rp : 0≤r:=Nat.cast_nonneg _
    have rs : r≤3*s:=rootWidth_real hk
    have bx : 0<x+r:=by linarith
    have one : 1≤x+r:=by linarith
    have lb : Real.log (x+r)≤Real.log 4+Real.log x :=by
      rw [←Real.log_mul (by norm_num : (4:ℝ)≠0) xp.ne']
      exact Real.log_le_log bx (by linarith)
    have line : Real.log (labelEnvelope k:ℝ)=Real.log 2+r*Real.log(x+r) :=by
      unfold labelEnvelope
      push_cast
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ bx.ne'),Real.log_pow]
    have cap:=mul_le_mul rs lb (Real.log_nonneg one) (by positivity)
    have ratio : 3*s*(Real.log 4+Real.log x)/x=3*(Real.log 4/s+Real.log x/s) :=by
      calc
        _=3*s*(Real.log 4+Real.log x)/(s*s) :=by rw [ss]
        _=_ :=by field_simp [sp.ne'] <;> ring
    change Real.log (labelEnvelope k:ℝ)/x≤Real.log 2/x+3*(Real.log 4/s+Real.log x/s)
    rw [line,add_div,←ratio]
    exact add_le_add_left (div_le_div_of_nonneg_right cap xp.le) _

theorem envelope_root_limit :
    Tendsto (fun k : ℕ=>(labelEnvelope k:ℝ)^(1/(k:ℝ))) atTop (𝓝 1) :=by
  have h:=Real.continuous_exp.continuousAt.tendsto.comp envelope_log_sublinear
  rw [Real.exp_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have kp : 0<k+rootWidth k:=by omega
  have epN : 0<labelEnvelope k:=by unfold labelEnvelope;positivity
  have ep : (0:ℝ)<labelEnvelope k:=by exact_mod_cast epN
  change Real.exp (Real.log (labelEnvelope k:ℝ)/(k:ℝ))=_
  simp [Real.rpow_def_of_pos ep,div_eq_mul_inv]

end Erdos77Rules

#print axioms Erdos77Rules.rootWidth_room
#print axioms Erdos77Rules.rootWidth_real
#print axioms Erdos77Rules.envelope_log_sublinear
#print axioms Erdos77Rules.envelope_root_limit

import RamseyRectangle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos77Rectangle

open Filter SimpleGraph

/-- Logarithmic upper bound for displacement in both Ramsey coordinates. -/
theorem log_rectangle (N a b p q t : ℕ) (ha : a≤N) (hb : b≤N) (tp : 0<t) :
    (Real.log (classicalRamsey (a+1+p) (b+1+q):ℝ) -
      Real.log (classicalRamsey (a+1) (b+1):ℝ))/((N:ℝ)+1) ≤
      1/(t:ℝ)+((p+q:ℕ):ℝ)/((N:ℝ)+1)*(Real.log 2+Real.log ((t:ℝ)+1)) := by
  let X : ℝ := classicalRamsey (a+1) (b+1)
  let Y : ℝ := classicalRamsey (a+1+p) (b+1+q)
  let d := p+q
  have xp : 0<X := by
    change (0:ℝ)<classicalRamsey (a+1) (b+1)
    exact_mod_cast (show 0<classicalRamsey (a+1) (b+1) from lower_one a b)
  have yp : 0<Y := by
    change (0:ℝ)<classicalRamsey (a+1+p) (b+1+q)
    rw [show a+1+p=a+p+1 by omega,show b+1+q=b+q+1 by omega]
    exact_mod_cast (show 0<classicalRamsey (a+p+1) (b+q+1) from lower_one (a+p) (b+q))
  have tpos : (0:ℝ)<t := by exact_mod_cast tp
  have t1 : (0:ℝ)<(t:ℝ)+1 := by positivity
  have nx : (0:ℝ)<(N:ℝ)+1 := by positivity
  have bound : Y*(t:ℝ)^N≤(2:ℝ)^d*((t:ℝ)+1)^(N+d)*X := by
    dsimp only [X,Y,d]
    exact_mod_cast rectangle_tilt N a b p q t ha hb
  have logs := Real.log_le_log (mul_pos yp (pow_pos tpos N)) bound
  rw [Real.log_mul yp.ne' (pow_ne_zero _ tpos.ne'),
    Real.log_mul (mul_ne_zero (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) (pow_ne_zero _ t1.ne')) xp.ne',
    Real.log_mul (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) (pow_ne_zero _ t1.ne'),
    Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_add N d] at logs
  have tilt : Real.log ((t:ℝ)+1)-Real.log (t:ℝ)≤1/(t:ℝ) := calc
    _ = Real.log (((t:ℝ)+1)/(t:ℝ)) := (Real.log_div t1.ne' tpos.ne').symm
    _ ≤ ((t:ℝ)+1)/(t:ℝ)-1 := Real.log_le_sub_one_of_pos (div_pos t1 tpos)
    _ = _ := by field_simp <;> ring
  have weighted := mul_le_mul_of_nonneg_left tilt (Nat.cast_nonneg N)
  change (Real.log Y-Real.log X)/((N:ℝ)+1) ≤
    1/(t:ℝ)+(d:ℝ)/((N:ℝ)+1)*(Real.log 2+Real.log ((t:ℝ)+1))
  apply (div_le_iff₀ nx).2
  have expand : (1/(t:ℝ)+(d:ℝ)/((N:ℝ)+1)*(Real.log 2+Real.log ((t:ℝ)+1)))*((N:ℝ)+1) =
    (N:ℝ)*(1/(t:ℝ))+1/(t:ℝ)+(d:ℝ)*(Real.log 2+Real.log ((t:ℝ)+1)) := by
    field_simp <;> ring
  rw [expand]
  nlinarith only [logs,weighted,one_div_nonneg.mpr tpos.le]

/-- Both clique coordinates may vary. Sublinear total displacement,
uniformly on the square of side N+1, has zero normalized logarithmic cost. -/
theorem sublinear_rectangle_log (N a b p q : ℕ → ℕ) (ha : ∀ i,a i≤N i) (hb : ∀ i,b i≤N i)
    (thin : Tendsto (fun i => ((p i+q i:ℕ):ℝ)/((N i:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => (Real.log (classicalRamsey (a i+1+p i) (b i+1+q i):ℝ)-
      Real.log (classicalRamsey (a i+1) (b i+1):ℝ))/((N i:ℝ)+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε eps
  obtain ⟨t,ht⟩ := exists_nat_gt (2/ε)
  have tp : (0:ℝ)<t := (by positivity : (0:ℝ)<2/ε).trans ht
  have tnat : 0<t := by exact_mod_cast tp
  have small : 1/(t:ℝ)<ε/2 := by
    apply (div_lt_iff₀ tp).2
    have factor := (div_lt_iff₀ eps).1 ht
    nlinarith only [factor]
  let K := Real.log 2+Real.log ((t:ℝ)+1)
  have terror : Tendsto (fun i => ((p i+q i:ℕ):ℝ)/((N i:ℝ)+1)*K) atTop (𝓝 0) := by
    simpa only [zero_mul] using thin.mul_const K
  have tiny := (tendsto_order.1 terror).2 (ε/2) (half_pos eps)
  filter_upwards [tiny] with i hi
  have basepos : (0:ℝ)<classicalRamsey (a i+1) (b i+1) := by
    exact_mod_cast (show 0<classicalRamsey (a i+1) (b i+1) from lower_one (a i) (b i))
  have mono : (classicalRamsey (a i+1) (b i+1):ℝ) ≤ classicalRamsey (a i+1+p i) (b i+1+q i) := by
    exact_mod_cast (Erdos77Mesoscopic.ramsey_mono (by omega : a i+1≤a i+1+p i) (by omega : b i+1≤b i+1+q i))
  have nonneg := div_nonneg (sub_nonneg.mpr (Real.log_le_log basepos mono))
    (show (0:ℝ)≤(N i:ℝ)+1 by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nonneg]
  have bound := log_rectangle (N i) (a i) (b i) (p i) (q i) t (ha i) (hb i) tnat
  change _ < ε/2 at hi
  dsimp only [K] at hi
  linarith only [bound,small,hi]

theorem sublinear_axis_log (d n : ℕ → ℕ)
    (thin : Tendsto (fun i => (d i:ℝ)/((n i:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (classicalRamsey (d i+1) (n i+1):ℝ)/((n i:ℝ)+1))
      atTop (𝓝 0) := by
  have narrow : Tendsto (fun i => ((d i+0:ℕ):ℝ)/((n i:ℝ)+1)) atTop (𝓝 0) := thin
  have h := sublinear_rectangle_log n (fun _ => 0) n d (fun _ => 0)
    (fun i => Nat.zero_le _) (fun i => le_rfl) narrow
  have edge (m : ℕ) : classicalRamsey 1 (m+1)=1 :=
    Nat.le_antisymm (Erdos77Certificate.classicalRamsey_one_le _) (lower_one 0 m)
  change Tendsto (fun i => (Real.log (classicalRamsey (1+d i) (n i+1):ℝ)-
    Real.log (classicalRamsey 1 (n i+1):ℝ))/((n i:ℝ)+1)) atTop (𝓝 0) at h
  simpa only [Nat.add_comm 1,edge,Nat.cast_one,Real.log_one,sub_zero] using h

/-- The actual Ramsey root converges to one along every sublinear axis,
without any assumption on the behavior of diagonal Ramsey roots. -/
theorem sublinear_axis_root (d n : ℕ → ℕ)
    (thin : Tendsto (fun i => (d i:ℝ)/((n i:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => (classicalRamsey (d i+1) (n i+1):ℝ)^(1/((n i:ℝ)+1)))
      atTop (𝓝 1) := by
  have loglim := sublinear_axis_log d n thin
  have expounds : Tendsto
      (fun i => Real.exp (Real.log (classicalRamsey (d i+1) (n i+1):ℝ)/((n i:ℝ)+1)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp loglim
  apply (tendsto_congr' ?_).1 expounds
  filter_upwards [] with i
  have rp : (0:ℝ)<classicalRamsey (d i+1) (n i+1) := by
    exact_mod_cast (show 0<classicalRamsey (d i+1) (n i+1) from lower_one (d i) (n i))
  rw [Real.rpow_def_of_pos rp,div_eq_mul_inv,one_div]

end Erdos77Rectangle

#print axioms Erdos77Rectangle.log_rectangle
#print axioms Erdos77Rectangle.sublinear_rectangle_log
#print axioms Erdos77Rectangle.sublinear_axis_log
#print axioms Erdos77Rectangle.sublinear_axis_root

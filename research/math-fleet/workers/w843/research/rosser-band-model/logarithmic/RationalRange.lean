import RationalLogBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Fleet687.Rosser.HornerBound

open Asymptotics Filter

abbrev levelExponent : ℝ := 322875/131072

private theorem binary_length_le_log (n : ℕ) (hn : 2≤n) :
    ((n.log2+1 : ℕ):ℝ) ≤ (2/Real.log 2)*Real.log (n:ℝ) := by
  have positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have two : (2:ℝ)≤n := by exact_mod_cast hn
  have low := Real.log_le_log (by norm_num : 0<(2:ℝ)) two
  have power : (2:ℝ)^n.log2 ≤ n := by
    exact_mod_cast Nat.log2_self_le (by omega : 0<n)
  have logarithm := Real.log_le_log (by positivity : 0<(2:ℝ)^n.log2) power
  rw [Real.log_pow] at logarithm
  calc
    _ ≤ (2*Real.log (n:ℝ))/Real.log 2 := by
      apply (le_div_iff₀ positive).mpr
      push_cast
      linarith
    _ = _ := by ring

private theorem remove_integral_power (u : ℝ) (hu : 0≤u) (n : ℕ) :
    (u^n)^(1/131072:ℝ) = u^((n:ℝ)/131072) := by
  rw [← Real.rpow_natCast_mul hu]
  congr 1
  ring

/-- The exact rational grid exponent carries only a logarithmic correction. -/
theorem registered_rational_log_bound
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    (fun x : ℕ => (Erdos687.Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x:ℝ)^levelExponent*(Real.log (x:ℝ))^7) := by
  obtain ⟨C,hC⟩ := uniform_rational_log_bound numbers
  let K := (C:ℝ)^(1/131072:ℝ)*(2:ℝ)^levelExponent*(2/Real.log 2)^7
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with x hx
  have hl : 0≤Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))
  let t := x.log2+1
  have original : (Erdos687.Y x : ℝ)^131072 ≤
      (C:ℝ)*(2*(x:ℝ))^322875*(t:ℝ)^917504 := by exact_mod_cast hC x hx
  have root := Real.rpow_le_rpow (by positivity) original (by norm_num : 0≤(1/131072:ℝ))
  have left : (((Erdos687.Y x : ℝ)^131072)^(1/131072:ℝ)) = (Erdos687.Y x : ℝ) := by
    rw [remove_integral_power _ (by positivity)]
    norm_num
  have middle : (((2*(x:ℝ))^322875)^(1/131072:ℝ)) = (2:ℝ)^levelExponent*(x:ℝ)^levelExponent := by
    rw [remove_integral_power _ (by positivity)]
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have last : (((t:ℝ)^917504)^(1/131072:ℝ)) = (t:ℝ)^7 := by
    rw [remove_integral_power _ (Nat.cast_nonneg _),show ((917504 : ℕ):ℝ)/131072 = ((7 : ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [left, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Nat.cast_nonneg C) (by positivity), middle, last] at root
  have lp := pow_le_pow_left₀ (Nat.cast_nonneg t) (binary_length_le_log x hx) 7
  have factor : 0≤(C:ℝ)^(1/131072:ℝ)*((2:ℝ)^levelExponent*(x:ℝ)^levelExponent) := by positivity
  have combined := root.trans (mul_le_mul_of_nonneg_left lp factor)
  change ‖(Erdos687.Y x:ℝ)‖ ≤ K*‖(x:ℝ)^levelExponent*(Real.log (x:ℝ))^7‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (C:ℝ)^(1/131072:ℝ)*((2:ℝ)^levelExponent*(x:ℝ)^levelExponent)*
        ((2/Real.log 2)*Real.log (x:ℝ))^7 := combined
    _ = _ := by dsimp only [K]; rw [mul_pow]; ring

/-- In the original canonical functions and filter, the estimate is little-o
for each exponent strictly above the geometric modulus exponent. -/
theorem registered_rational_little_o
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∀ ε : ℝ, 191803/131072 < ε →
      (fun x : ℕ => (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ => (x:ℝ)^(1+ε)) := by
  intro ε he
  let d := 1+ε-levelExponent
  have hd : 0<d := by dsimp only [d,levelExponent]; linarith
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logs : (fun x : ℕ => (Real.log (x:ℝ))^7) =o[atTop] (fun x : ℕ => (x:ℝ)^d) := by
    have analytic := (isLittleO_log_rpow_rpow_atTop ((7 : ℕ):ℝ) hd).comp_tendsto cast
    simpa only [Function.comp_apply,Real.rpow_natCast] using analytic
  have same := isBigO_refl (fun x : ℕ => (x:ℝ)^levelExponent) atTop
  apply (registered_rational_log_bound numbers).trans_isLittleO
  refine (same.mul_isLittleO logs).congr' (Filter.Eventually.of_forall (fun _ => rfl)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
  change (x:ℝ)^levelExponent*(x:ℝ)^d = (x:ℝ)^(1+ε)
  rw [← Real.rpow_add (by exact_mod_cast (show 0<x by omega))]
  congr 1
  dsimp only [d]
  ring

theorem registered_rational_range
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∀ ε : ℝ, 191803/131072 < ε →
      (fun x : ℕ => (Erdos687.Y x : ℝ)) =O[atTop] (fun x : ℕ => (x:ℝ)^(1+ε)) :=
  fun ε he => (registered_rational_little_o numbers ε he).isBigO

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.registered_rational_log_bound
#print axioms Fleet687.Rosser.HornerBound.registered_rational_little_o
#print axioms Fleet687.Rosser.HornerBound.registered_rational_range

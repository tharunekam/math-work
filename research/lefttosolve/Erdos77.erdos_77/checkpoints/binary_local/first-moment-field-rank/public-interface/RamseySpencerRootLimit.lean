module
public import RamseySpencerOrders
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos77Spencer

open Filter

/-- Choosing the best admissible order among all integers, independently
at each k, gives normalized roots tending to sqrt 2. -/
theorem optimal_order_root_limit (N : ℕ → ℕ)
    (optimal : ∀ᶠ k in atTop, admissible k (N k) ∧ ∀ m,admissible k m → m≤N k) :
    Tendsto (fun k : ℕ => (N k:ℝ)^(1/(k:ℝ))) atTop (nhds (Real.sqrt 2)) := by
  let c := Real.log 2
  have cp : 0<c := Real.log_pos (by norm_num)
  have bounded : ∀ᶠ k in atTop,
      c/2-2*c/(k:ℝ) ≤ Real.log (N k)/(k:ℝ) ∧
      Real.log (N k)/(k:ℝ) ≤ c/2+Real.log (k:ℝ)/(k:ℝ) := by
    filter_upwards [eventually_ge_atTop 248,optimal] with k hk h
    have ⟨lower,upper⟩ := large_order_bracket k hk
    have lowN := h.2 _ lower
    have highN := (upper _ h.1).le
    have small : 2^(k/2-1)≤N k := by
      have v := Nat.mul_le_mul_right (2^(k/2-1)) (show 1≤k by omega)
      rw [Nat.one_mul] at v
      exact v.trans lowN
    have realLow : (2:ℝ)^(k/2-1)≤(N k:ℝ) := by exact_mod_cast small
    have realHigh : (N k:ℝ)≤(k:ℝ)*(2:ℝ)^(k/2) := by exact_mod_cast highN
    have realK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have realN := lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ)<2) _) realLow
    have ll := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) realLow
    have uu := Real.log_le_log realN realHigh
    rw [Real.log_pow] at ll
    rw [Real.log_mul realK.ne' (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)),Real.log_pow] at uu
    have i1 : (k:ℝ)≤2*((k/2-1:ℕ):ℝ)+3 := by exact_mod_cast (show k≤2*(k/2-1)+3 by omega)
    have i2 : 2*((k/2:ℕ):ℝ)≤(k:ℝ) := by exact_mod_cast (show 2*(k/2)≤k by omega)
    have l1 : ((k:ℝ)/2-2)*c≤Real.log (N k) :=
      (mul_le_mul_of_nonneg_right (by linarith only [i1]) cp.le).trans ll
    have u1 : Real.log (N k)≤Real.log (k:ℝ)+(k:ℝ)/2*c :=
      uu.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith only [i2]) cp.le) _)
    constructor
    · calc
        _ = (((k:ℝ)/2-2)*c)/(k:ℝ) := by field_simp [realK.ne']; ring
        _ ≤ _ := div_le_div_of_nonneg_right l1 realK.le
    · calc
        _ ≤ (Real.log (k:ℝ)+(k:ℝ)/2*c)/(k:ℝ) := div_le_div_of_nonneg_right u1 realK.le
        _ = _ := by field_simp [realK.ne']; ring
  have cst : Tendsto (fun _ : ℕ => c/2) atTop (nhds (c/2)) := tendsto_const_nhds
  have low : Tendsto (fun k : ℕ => c/2-2*c/(k:ℝ)) atTop (nhds (c/2)) := by
    have z : Tendsto (fun k : ℕ => 2*c/(k:ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using cst.sub z
  have upper : Tendsto (fun k : ℕ => c/2+Real.log (k:ℝ)/(k:ℝ)) atTop (nhds (c/2)) := by
    have z : Tendsto (fun k : ℕ => Real.log (k:ℝ)/(k:ℝ)) atTop (nhds 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa only [add_zero] using cst.add z
  have logs : Tendsto (fun k : ℕ => Real.log (N k)/(k:ℝ)) atTop (nhds (c/2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' low upper (bounded.mono fun _ h => h.1) (bounded.mono fun _ h => h.2)
  have target : Real.exp (c/2)=Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp only [c]
    congr 1
    ring
  rw [←target]
  apply (Real.continuous_exp.continuousAt.tendsto.comp logs).congr'
  filter_upwards [eventually_ge_atTop 248,optimal] with k hk h
  have order := h.2 _ (large_order_bracket k hk).1
  have positive : 0<N k := Nat.lt_of_lt_of_le
    (Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0<2))) order
  have realN : (0:ℝ)<N k := by exact_mod_cast positive
  change Real.exp (Real.log (N k)/(k:ℝ))=(N k:ℝ)^(1/(k:ℝ))
  rw [Real.rpow_def_of_pos realN,div_eq_mul_inv,one_mul,div_eq_mul_inv]

/-- A maximizing profile exists and has this precise rooted asymptotic. -/
theorem exists_optimal_profile :
    ∃ N : ℕ → ℕ, (∀ k,248≤k → admissible k (N k) ∧ ∀ m,admissible k m → m≤N k) ∧
      Tendsto (fun k : ℕ => (N k:ℝ)^(1/(k:ℝ))) atTop (nhds (Real.sqrt 2)) := by
  classical
  let N (k : ℕ) := if h : 248≤k then Classical.choose (exists_optimal_order k h) else 0
  have h (k : ℕ) (hk : 248≤k) : admissible k (N k) ∧ ∀ m,admissible k m → m≤N k := by
    simpa only [N,dif_pos hk] using Classical.choose_spec (exists_optimal_order k hk)
  refine ⟨N,h,optimal_order_root_limit N ?_⟩
  filter_upwards [eventually_ge_atTop 248] with k hk
  exact h k hk

end Erdos77Spencer

#print axioms Erdos77Spencer.optimal_order_root_limit

#print axioms Erdos77Spencer.exists_optimal_profile

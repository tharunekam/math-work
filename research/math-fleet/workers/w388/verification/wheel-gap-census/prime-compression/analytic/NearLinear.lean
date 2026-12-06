import PowerGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Conditional comparison of the actual two canonical growth functions.
The hypothesis is the conjectural subpolynomial-exponent estimate for Y.
No unresolved declaration about either function is invoked. -/

namespace WheelPrimeCompression

open Filter Asymptotics

abbrev NearLinear (f : ℕ → ℕ) : Prop :=
  ∀ ε > (0 : ℝ), (fun k : ℕ => (f k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ)^(1+ε))

/-- An arbitrarily small power slack absorbs both the implicit constant and rounding. -/
theorem power_grid_of_near_linear {f : ℕ → ℕ} (h : NearLinear f) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ t : ℕ in atTop, f (t^m) ≤ t^(m+1) := by
  let δ : ℝ := 1/(2*(m:ℝ))
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,_,est⟩ := (h δ dp).exists_pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp est.bound
  have tends : Tendsto (fun t : ℕ => (t:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max K 1), tends.eventually_ge_atTop C] with t ht hC
  have tp : 0 < t := by omega
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  have hmOne : 1 ≤ m := hm
  have kt : K ≤ t^m := calc
    K ≤ t := by omega
    _ = t^1 := (pow_one t).symm
    _ ≤ t^m := Nat.pow_le_pow_right tp hmOne
  have b : (f (t^m):ℝ) ≤ C * (((t^m : ℕ):ℝ)^(1+δ)) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ f (t^m) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hK (t^m) kt
  have prod : (m:ℝ)*(1+δ) = (m:ℝ)+(1/2:ℝ) := by
    dsimp [δ]
    field_simp [mp.ne']
    <;> ring
  have target : ((t^m:ℕ):ℝ)^(1+δ) = (t:ℝ)^((m:ℝ)+(1/2:ℝ)) := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul tr.le,prod]
  have main : (f (t^m):ℝ) ≤ (t:ℝ)^(m+1) := calc
    (f (t^m):ℝ) ≤ C * ((t:ℝ)^((m:ℝ)+(1/2:ℝ))) := by rw [←target]; exact b
    _ ≤ (t:ℝ)^(1/2:ℝ) * (t:ℝ)^((m:ℝ)+(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (t:ℝ)^((m:ℝ)+1) := by
      rw [←Real.rpow_add tr]
      congr 1
      ring
    _ = (t:ℝ)^(m+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using (Real.rpow_natCast (t:ℝ) (m+1))
  exact_mod_cast main

/-- The open near-linear cutoff estimate implies Vaughan's near-linear
estimate uniformly for every positive integer modulus with at most k prime factors. -/
theorem near_linear_jacobsthal_of_near_linear_Y (hyp : NearLinear Erdos687.Y) :
    NearLinear Erdos970.jacobsthalFunction := by
  intro ε εpos
  obtain ⟨r,hr⟩ := exists_nat_gt (7/ε)
  have rp : (0:ℝ) < r := lt_trans (by positivity : 0 < 7/ε) hr
  have expBound : (1/(r:ℝ))*((r+7:ℕ):ℝ) ≤ 1+ε := by
    have seven := (div_lt_iff₀ εpos).mp hr
    calc (1/(r:ℝ))*((r+7:ℕ):ℝ) = ((r:ℝ)+7)/(r:ℝ) := by push_cast; ring
      _ ≤ 1+ε := (div_le_iff₀ rp).mpr (by nlinarith only [seven])
  obtain ⟨T,good⟩ := eventually_atTop.mp
    (power_grid_of_near_linear hyp (r+6) (by omega))
  let L := max T (8*(r+6)+1)
  have rootpos : 0 < 1/(r:ℝ) := by positivity
  have roots : Tendsto (fun k : ℕ => (k:ℝ)^(1/(r:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop rootpos).comp tendsto_natCast_atTop_atTop
  apply isBigO_iff.mpr
  refine ⟨(2:ℝ)^(r+7)+1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),roots.eventually_ge_atTop (L:ℝ)] with k hk largeRoot
  let x : ℝ := (k:ℝ)^(1/(r:ℝ))
  let t : ℕ := ⌈x⌉₊
  have oneK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have posK : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have oneX : 1 ≤ x := Real.one_le_rpow oneK rootpos.le
  have xt : x ≤ (t:ℝ) := Nat.le_ceil x
  have twice : (t:ℝ) ≤ 2*x := by
    have h' := Nat.ceil_lt_add_one (show 0≤x by linarith)
    dsimp [t]
    linarith
  have lt' : L ≤ t := by exact_mod_cast ((show (L:ℝ) ≤ x from largeRoot).trans xt)
  have gt : 8*(r+6) < t := by dsimp [L] at lt'; omega
  have kpow : x^r = (k:ℝ) := by
    dsimp [x]
    rw [←Real.rpow_mul_natCast posK, div_mul_cancel₀ _ rp.ne',Real.rpow_one]
  have tk : k ≤ t^r := by
    have le : (k:ℝ) ≤ (t:ℝ)^r := kpow.symm.le.trans
      (pow_le_pow_left₀ (by linarith) xt r)
    exact_mod_cast le
  have hg := jacobsthal_on_power_grid t r k gt tk (good t (by dsimp [L] at lt'; omega))
  have geOne : (1:ℝ) ≤ (k:ℝ)^(1+ε) := Real.one_le_rpow oneK (by linarith)
  have hpow : x^(r+7) ≤ (k:ℝ)^(1+ε) := by
    dsimp [x]
    rw [←Real.rpow_mul_natCast posK]
    exact Real.rpow_le_rpow_of_exponent_le oneK expBound
  have main : (Erdos970.jacobsthalFunction k:ℝ) ≤
      ((2:ℝ)^(r+7)+1) * (k:ℝ)^(1+ε) := calc
    _ ≤ (t:ℝ)^(r+7)+1 := by exact_mod_cast hg
    _ ≤ (2*x)^(r+7)+1 := add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg t) twice (r+7)) (le_refl (1:ℝ))
    _ = (2:ℝ)^(r+7)*x^(r+7)+1 := by rw [mul_pow]
    _ ≤ (2:ℝ)^(r+7)*((k:ℝ)^(1+ε))+(k:ℝ)^(1+ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity)) geOne
    _ = _ := by ring
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ Erdos970.jacobsthalFunction k by positivity),
    abs_of_nonneg (Real.rpow_nonneg posK _)] using main

#print axioms power_grid_of_near_linear
#print axioms near_linear_jacobsthal_of_near_linear_Y

end WheelPrimeCompression

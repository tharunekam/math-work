import ResidualEulerExtremum6070
import ResidualOuterSupport6070

/-! The outer stripping equation excludes the unique possible residual
balance for exponent 19. -/

namespace ResidualNineteenOuter6070

open ResidualEulerExtremum6070

theorem core_43691_impossible (T : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (pr : ∀ p ∈ T, p.Prime) (three : 3 ∉ T) (size : T.card ≤ 15)
    (bal : 43691*((1+43691^k)*∏ p ∈ T, (1+p)) = 65536*43691^k*∏ p ∈ T, p) : False := by
  have hq : Nat.Prime 43691 := by norm_num1
  have inner := ResidualOuterSupport6070.outer_residues (j:=1) (k:=k) (B:=16)
    T hq (by decide) (by decide) three pr (by simpa using bal)
  have ratio := fifteen_prime_ratio T pr inner size
  have value : (∏ p ∈ T, factor p) =
      ((∏ p ∈ T, (1+p) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ) := by
    simp [factor, Finset.prod_div_distrib, Nat.cast_prod, add_comm]
  rw [value] at ratio
  have dp : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (pr p hp).pos)
  have dp' : (0:ℚ) < (∏ p ∈ T, p : ℕ) := by exact_mod_cast dp
  rw [div_lt_div_iff₀ dp' (by norm_num)] at ratio
  have bound : 100*(∏ p ∈ T,(1+p)) ≤ 149*∏ p ∈ T,p := by
    rw [Nat.mul_comm 100]
    exact_mod_cast le_of_lt ratio
  have ineq : (100*(65536*43691^k))*(∏ p ∈ T,p) ≤
      (149*(43691*(1+43691^k)))*(∏ p ∈ T,p) := by
    calc
      _ = 100*(65536*43691^k*∏ p ∈ T,p) := by ac_rfl
      _ = 100*(43691*((1+43691^k)*∏ p ∈ T,(1+p))) := by rw [bal]
      _ = (43691*(1+43691^k))*(100*∏ p ∈ T,(1+p)) := by ac_rfl
      _ ≤ (43691*(1+43691^k))*(149*∏ p ∈ T,p) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
  have impossible := Nat.le_of_mul_le_mul_right ineq dp
  have low : 43691^2 ≤ 43691^k := Nat.pow_le_pow_of_le (by decide) hk
  omega

end ResidualNineteenOuter6070

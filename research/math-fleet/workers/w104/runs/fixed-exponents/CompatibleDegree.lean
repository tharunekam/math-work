prelude
import Init.Data.Nat.Coprime
import Init.Data.Nat.Lcm
import Init.Omega
import Init.RCases

namespace MathFleet.W23.CompatibleDegree

private theorem factor_power (x : Nat) (hx : 0 < x) (m : Nat) :
    x - 1 ∣ x^m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hp := Nat.one_le_pow k x hx
    have hid : x^k = (x-1)*w + 1 := by omega
    refine ⟨w*x+1, ?_⟩
    rw [Nat.pow_succ, hid, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega

/-- A root of exact degree r occurs in an even permutation dimension iff
    the smallest possible even dimension already permits the exponent. -/
theorem exists_compatible_iff {d r : Nat} (hr : 0 < r) :
    (∃ n : Nat, 0 < n ∧ 2 ∣ n ∧ r ∣ n ∧ Nat.Coprime d (2^n-1)) ↔
      Nat.Coprime d (2^Nat.lcm 2 r-1) := by
  constructor
  · rintro ⟨n, _, h2, hdiv, hc⟩
    have hln := Nat.lcm_dvd h2 hdiv
    obtain ⟨k, hk⟩ := hln
    have hM : 2^Nat.lcm 2 r-1 ∣ 2^n-1 := by
      rw [hk, Nat.pow_mul]
      exact factor_power _ (Nat.two_pow_pos _) _
    apply Nat.dvd_one.mp
    have h := Nat.gcd_dvd_gcd_of_dvd_right d hM
    rw [show Nat.gcd d (2^n-1)=1 from hc] at h
    exact h
  · intro h
    exact ⟨_, Nat.lcm_pos (by decide) hr, Nat.dvd_lcm_left 2 r, Nat.dvd_lcm_right 2 r, h⟩

#print axioms exists_compatible_iff
end MathFleet.W23.CompatibleDegree

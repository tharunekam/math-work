import W34ParitySquare
import W34GraphExponent

/-! # The power-of-two factor obstruction for odd B3 graphs -/

namespace W34OddGraphArithmetic

theorem four_dvd_large_factor {x s : ℕ} (hx : 2 < x) (hd : x ∣ 2^s) : 4 ∣ x := by
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | zero => norm_num at hx
  | succ j =>
    cases j with
    | zero => norm_num at hx
    | succ j =>
      refine ⟨2^j,?_⟩
      rw [pow_succ,pow_succ]
      ring

theorem factors_impossible {m k s : ℕ} (hm : 5 ≤ m) (hodd : k%2=1)
    (hsq : m=k^2+2) (hprod : (m-k)*(m+k)=2^s) : False := by
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hsq <;> omega
  have hmul := Nat.mul_le_mul_right k hk
  have hlt : 2 < m-k := by
    rw [pow_two] at hsq
    omega
  have hx := four_dvd_large_factor hlt (show m-k ∣ 2^s from ⟨m+k,hprod.symm⟩)
  have hy := four_dvd_large_factor (show 2 < m+k by omega)
    (show m+k ∣ 2^s from ⟨m-k,by rw [← hprod,Nat.mul_comm]⟩)
  omega

theorem integer_order_impossible {m t s : ℕ} (hm : 5 ≤ m) {z : ℤ}
    (ho : z%2=1) (hsq : z^2=(m:ℤ)-2)
    (ht : (2:ℤ)*(t:ℤ)=(m:ℤ)^2-(m:ℤ)+2) (hpow : t=2^s) : False := by
  let k := z.natAbs
  have hkc : (k:ℤ)=|z| := Int.natCast_natAbs z
  have hksq : (k:ℤ)^2=z^2 := by rw [hkc,sq_abs]
  have hkn : m=k^2+2 := by
    exact_mod_cast (show (m:ℤ)=(k:ℤ)^2+2 by linarith)
  have hkodd : k%2=1 := by
    by_cases h : 0≤z
    · rw [abs_of_nonneg h] at hkc
      omega
    · rw [abs_of_neg (lt_of_not_ge h)] at hkc
      omega
  have hk : k ≤ m := by
    by_cases h : k=0
    · omega
    have he := Nat.mul_le_mul_right k (show 1≤k by omega)
    rw [pow_two] at hkn
    omega
  have hprod : (m-k)*(m+k)=2*t := by
    have he : ((m:ℤ)-(k:ℤ))*((m:ℤ)+(k:ℤ))=2*(t:ℤ) := by nlinarith
    exact_mod_cast (show ((m-k:ℕ):ℤ)*((m:ℤ)+(k:ℤ))=2*(t:ℤ) by
      rw [Nat.cast_sub hk]; exact he)
  apply factors_impossible (s:=s+1) hm hkodd hkn
  rw [hprod,hpow,pow_succ,Nat.mul_comm]

end W34OddGraphArithmetic

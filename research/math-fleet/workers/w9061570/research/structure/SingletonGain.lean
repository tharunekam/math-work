prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- Clear the denominator of the fixed-point gain at exponent 7s+30. -/
theorem singleton_gain_cutoff (s : Nat) :
    100^s * 10^27 * (7*s+30) ≤ 402245102011858274169 * 2^(7*s+28) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    have hstep : 100*(7*(s+1)+30) ≤ 128*(7*s+30) := by omega
    calc
      100^(s+1) * 10^27 * (7*(s+1)+30) =
          (100^s * 10^27) * (100*(7*(s+1)+30)) := by
            simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (100^s * 10^27) * (128*(7*s+30)) :=
        Nat.mul_le_mul_left _ hstep
      _ = (100^s * 10^27 * (7*s+30)) * 128 := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (402245102011858274169 * 2^(7*s+28))*128 :=
        Nat.mul_le_mul_right 128 ih
      _ = 402245102011858274169 * 2^(7*(s+1)+28) := by
        rw [show 7*(s+1)+28 = (7*s+28)+7 by omega, Nat.pow_add]
        change (402245102011858274169 * 2^(7*s+28))*128 =
          402245102011858274169 * (2^(7*s+28)*128)
        exact Nat.mul_assoc _ _ _

/-- The cleared gain deficit holds at every larger exponent. -/
theorem singleton_gain_tail (s k : Nat) :
    100^s * 10^27 * (7*s+30+k) ≤ 402245102011858274169 * 2^(7*s+28+k) := by
  induction k with
  | zero => simpa using singleton_gain_cutoff s
  | succ k ih =>
    have hd : 7*s+30+(k+1) ≤ (7*s+30+k)*2 := by omega
    calc
      100^s * 10^27 * (7*s+30+(k+1)) ≤
          (100^s * 10^27) * ((7*s+30+k)*2) := Nat.mul_le_mul_left _ hd
      _ = (100^s * 10^27 * (7*s+30+k))*2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (402245102011858274169 * 2^(7*s+28+k))*2 :=
        Nat.mul_le_mul_right 2 ih
      _ = 402245102011858274169 * 2^(7*s+28+(k+1)) := by
        rw [show 7*s+28+(k+1) = (7*s+28+k)+1 by omega, Nat.pow_succ]
        exact Nat.mul_assoc _ _ _

/-- Interpreting s as the singleton count gives the uniform exponent cap. -/
theorem exponent_le_of_singleton_gain (s e : Nat)
    (h : 402245102011858274169 * 2^(e-2) < 100^s * 10^27 * e) :
    e ≤ 7*s+29 := by
  by_cases he : e ≤ 7*s+29
  · exact he
  · have hc := singleton_gain_tail s (e-(7*s+30))
    have h₁ : 7*s+30+(e-(7*s+30)) = e := by omega
    have h₂ : 7*s+28+(e-(7*s+30)) = e-2 := by omega
    rw [h₁, h₂] at hc
    omega

end OeisA67599Research

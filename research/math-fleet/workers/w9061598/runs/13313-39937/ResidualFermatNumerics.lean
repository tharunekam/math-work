import Std

/-! The fixed residual is a base-two pseudoprime. Base three detects
a common-divisor obstruction to it being any prime power. The modular
digit recurrence follows @astandrik's accepted code and the W9061598
two-cofactor calculation. -/

namespace E1052ResidualFermat

abbrev residual : Nat := (2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937)

set_option maxRecDepth 16384 in
theorem base_three_gcd :
    Nat.gcd residual ((3 ^ (residual - 1) % residual) - 1) = 1 := by
  let residue16 (a m f : Nat) : Nat → Nat :=
    Nat.rec (fun _ => 1 % m)
      (fun _ ih e => ((ih (e / 16)) ^ 16 * a ^ (e % 16)) % m) f
  have correct (a m f e : Nat) (bound : e < 16 ^ f) :
      residue16 a m f e = a ^ e % m := by
    induction f generalizing e with
    | zero =>
      have he : e = 0 := by simpa using bound
      subst e
      rfl
    | succ f ih =>
      have small : e / 16 < 16 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        simpa only [Nat.pow_succ] using bound)
      rw [show residue16 a m (f+1) e = ((residue16 a m f (e/16))^16 * a^(e%16))%m from rfl, ih _ small]
      have hpow := Nat.pow_mod (a ^ (e / 16)) 16 m
      have he : (e / 16) * 16 + e % 16 = e := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod e 16
      calc
        ((a ^ (e / 16) % m) ^ 16 * a ^ (e % 16)) % m =
            (((a ^ (e / 16) % m) ^ 16 % m) * a ^ (e % 16)) % m :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = (((a ^ (e / 16)) ^ 16 % m) * a ^ (e % 16)) % m := by rw [← hpow]
        _ = (a ^ ((e / 16) * 16 + e % 16)) % m := by
          rw [Nat.mod_mul_mod, Nat.pow_add, Nat.pow_mul]
        _ = a ^ e % m := by rw [he]
  have size : residual - 1 < 16 ^ 761 := by decide +kernel
  have check : Nat.gcd residual (residue16 3 residual 761 (residual - 1) - 1) = 1 := by
    decide +kernel
  exact (congrArg (fun v => Nat.gcd residual (v - 1))
    (correct 3 residual 761 (residual - 1) size)).symm.trans check

theorem numerical_data : 1 < residual ∧ ¬ 2 ∣ residual ∧ ¬ 3 ∣ residual ∧
    residual % 3 = 2 := by decide +kernel

theorem coprime_sources :
    Nat.gcd residual (((13313 ^ 64 + 1) / 2) * ((39937 ^ 64 + 1) / 2) *
      (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * 13313 * 39937 * (2 ^ 256 + 1))) = 1 := by
  decide +kernel

end E1052ResidualFermat

prelude
import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Omega
namespace E1052Simultaneous.FixedResidual
private theorem chunk_0 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 1) = 1 := by decide +kernel

private theorem chunk_1 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 4097) = 1 := by decide +kernel

private theorem chunk_2 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 8193) = 1 := by decide +kernel

private theorem chunk_3 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 12289) = 1 := by decide +kernel

private theorem chunk_4 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 16385) = 1 := by decide +kernel

private theorem chunk_5 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 20481) = 1 := by decide +kernel

private theorem chunk_6 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 24577) = 1 := by decide +kernel

private theorem chunk_7 : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun j => 512*j+1) (fun t ih j => ih j * ih (j+2^t)) 12 28673) = 1 := by decide +kernel

set_option maxRecDepth 4096 in
theorem no_small_factor (k : Nat) (pos : 1 ≤ k) (hi : k < 32769) :
    ¬ (512*k+1) ∣ ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) := by
  let prod (h : Nat) : Nat → Nat := Nat.rec (fun j => 512*j+1)
    (fun t ih j => ih j * ih (j+2^t)) h
  have member (h start j : Nat) (lo : start ≤ j) (bound : j < start+2^h) :
      (512*j+1) ∣ prod h start := by
    induction h generalizing start with
    | zero =>
      have eq : j = start := by simp only [Nat.pow_zero] at bound; omega
      subst j
      exact Nat.dvd_refl _
    | succ h ih =>
      change (512*j+1) ∣ prod h start * prod h (start+2^h)
      by_cases left : j < start+2^h
      · exact Nat.dvd_trans (ih start lo left) (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans (ih (start+2^h) (by omega) (by rw [Nat.pow_succ] at bound; omega))
          (Nat.dvd_mul_left _ _)
  have checked (start : Nat) (lo : start ≤ k) (up : k < start+4096)
      (cop : Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) (prod 12 start) = 1) : ¬ (512*k+1) ∣ ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : Nat) := by
    intro divides
    have both := Nat.dvd_gcd divides (member 12 start k lo up)
    rw [cop] at both
    have eq := Nat.eq_one_of_dvd_one both
    omega
  by_cases h0 : k < 4097
  · exact checked 1 (by omega) h0 chunk_0
  by_cases h1 : k < 8193
  · exact checked 4097 (by omega) h1 chunk_1
  by_cases h2 : k < 12289
  · exact checked 8193 (by omega) h2 chunk_2
  by_cases h3 : k < 16385
  · exact checked 12289 (by omega) h3 chunk_3
  by_cases h4 : k < 20481
  · exact checked 16385 (by omega) h4 chunk_4
  by_cases h5 : k < 24577
  · exact checked 20481 (by omega) h5 chunk_5
  by_cases h6 : k < 28673
  · exact checked 24577 (by omega) h6 chunk_6
  exact checked 28673 (by omega) hi chunk_7

#print axioms no_small_factor
end E1052Simultaneous.FixedResidual

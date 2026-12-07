import FormalConjectures.OEIS.«67599»
import Mathlib.Data.Nat.Digits.Lemmas

namespace OeisA67599Research

private def decimalPlace (x : ℕ) : ℕ := 10 ^ (Nat.digits 10 x).length

-- This decimal width bound follows the canonical three-prime proof by SHIN09-git.
private theorem decimalPlace_le {x : ℕ} (hx : 0 < x) : decimalPlace x ≤ 10*x := by
  have hh : 0 < (Nat.digits 10 x).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 (by simp; omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).1
    (show k < (Nat.digits 10 x).length by omega)
  simp only [decimalPlace, hk, pow_succ]
  omega

theorem prime_power_encoding {p : ℕ} (hp : p.Prime) (k : ℕ) :
    OeisA67599.a (p^(k+1)) = p * (10 ^ (Nat.digits 10 (k+1)).length) + (k+1) := by
  have hn : 2 ≤ p^(k+1) := hp.two_le.trans
    (by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ k+1 by omega)))
  have hd : (List.replicate (k+1) p).dedup = [p] := by
    simp [List.replicate_dedup]
  rw [OeisA67599.a, if_neg (Nat.not_lt.mpr hn), hp.primeFactorsList_pow, hd]
  simp [List.count_replicate, OeisA67599.concatenateNats]

private theorem growth_seven (t : ℕ) : 11*(7+t+1) < 2^(7+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 7+(t+1) = (7+t)+1 by omega, pow_succ]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The decimal encoding has no nontrivial fixed point supported on one prime. -/
theorem no_prime_power_fixed_point {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    OeisA67599.a (p^e) ≠ p^e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  rw [prime_power_encoding hp k]
  intro hf
  change p * decimalPlace (k+1) + (k+1) = p^(k+1) at hf
  by_cases hk0 : k = 0
  · subst k
    have hp10 : decimalPlace 1 = 10 := by decide
    simp only [Nat.zero_add, pow_one, hp10] at hf
    omega
  have hr := Nat.mul_le_mul_left p (decimalPlace_le (Nat.succ_pos k))
  have hone : k+1 ≤ p*(k+1) := by
    simpa using (Nat.mul_le_mul_right (k+1) (show 1 ≤ p from hp.pos))
  have hu : p^k ≤ 11*(k+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ hp.pos
    calc p*p^k = p^(k+1) := by rw [pow_succ, Nat.mul_comm p]
         _ = p*decimalPlace (k+1)+(k+1) := hf.symm
         _ ≤ p*(11*(k+1)) := by nlinarith only [hr, hone]
  have hlow := Nat.pow_le_pow_left hp.two_le k
  have hk : k < 7 := by
    by_contra! h
    have hmore := growth_seven (k-7)
    rw [show 7+(k-7)=k by omega] at hmore
    omega
  have hpk : p ≤ p^k := by
    simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega))
  have hsmall : ∀ (v : Fin 78) (x : Fin 8), v.val.Prime → 0 < x.val →
      v.val * decimalPlace x.val + x.val ≠ v.val^x.val := by decide +kernel
  exact hsmall ⟨p, by omega⟩ ⟨k+1, by omega⟩ hp (by simp) hf

end OeisA67599Research

namespace OeisA67599Research

/-- The first index permitted by the canonical three-prime R2.H1 has
the proper factor 5843. Its predecessors were already excluded in R2. -/
theorem third_R2_candidate_composite :
    ¬ Nat.Prime ((35730 * 10^(12460+83338*2)+1)/83339) := by
  intro hp
  have h := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 5843)).mp (by decide +kernel)
  exact (show 5843 ≠ (35730*10^(12460+83338*2)+1)/83339 by decide +kernel) h

end OeisA67599Research

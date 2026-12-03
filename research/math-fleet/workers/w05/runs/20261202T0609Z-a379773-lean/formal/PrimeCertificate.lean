import Mathlib
namespace A379773.PrimeCertificate

/-- Checks a dyadic block of candidate divisors. The balanced recursion lets the
kernel verify large prime certificates without a long linear reduction stack. -/
def clear (p a : ℕ) : ℕ → Bool
  | 0 => !((p % a) == 0)
  | k+1 => clear p a k && clear p (a+2^k) k

theorem clear_spec {p a k q : ℕ} (h : clear p a k = true) (ha : a ≤ q)
    (hb : q < a+2^k) : ¬ q ∣ p := by
  induction k generalizing a with
  | zero =>
    have hq : q = a := by simp at hb; omega
    subst q
    simpa [clear,Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    simp only [clear,Bool.and_eq_true] at h
    rw [pow_succ] at hb
    by_cases hle : q<a+2^k
    · exact ih h.1 ha hle
    · exact ih h.2 (by omega) (by omega)

theorem certify (p k : ℕ) (hp : 2 ≤ p) (hlim : p < (2+2^k)^2)
    (hc : clear p 2 k = true) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,fun q hq hl => clear_spec hc hq (hl.trans_lt ?_)⟩
  apply Nat.sqrt_lt.mpr
  simpa only [sq] using hlim

end A379773.PrimeCertificate

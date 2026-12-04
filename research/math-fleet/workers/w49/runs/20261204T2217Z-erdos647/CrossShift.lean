import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.GCD.Basic

namespace Erdos647CrossShift

/-- Once the large cofactor is coprime to the displacement, every divisor of the
    displacement has the same divisibility test at the later shift as at `a`. -/
theorem divisor_transfer {n i k a p d : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    (hfac : n - i = a * p) (hd : d ∣ k - i) (hcop : (k - i).Coprime p) :
    d ∣ n - k ↔ d ∣ a := by
  have heq : n - k + (k - i) = n - i := by omega
  have hdc : d.Coprime p := Nat.Coprime.of_dvd_left hd hcop
  constructor
  · intro h
    have hsum := Nat.dvd_add h hd
    rw [heq, hfac] at hsum
    exact hdc.dvd_mul_right.mp hsum
  · intro h
    have hmul : d ∣ n - i := by
      rw [hfac]
      exact dvd_mul_of_dvd_left h p
    have hsub := Nat.dvd_sub hmul hd
    have hs : n - i - (k - i) = n - k := by omega
    rwa [hs] at hsub

/-- The complete prime-power content shared with the displacement. -/
theorem gcd_transfer {n i k a p : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    (hfac : n - i = a * p) (hcop : (k - i).Coprime p) :
    Nat.gcd (n - k) (k - i) = Nat.gcd a (k - i) := by
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_right (n - k) (k - i)
    exact Nat.dvd_gcd ((divisor_transfer hi hk hfac hd hcop).mp (Nat.gcd_dvd_left _ _)) hd
  · have hd := Nat.gcd_dvd_right a (k - i)
    exact Nat.dvd_gcd ((divisor_transfer hi hk hfac hd hcop).mpr (Nat.gcd_dvd_left _ _)) hd

/-- The identity holds for every later shift short of the large prime cofactor. -/
theorem gcd_transfer_short {n i k a p : ℕ} (hi : i < k) (hk : k ≤ n)
    (hfac : n - i = a * p) (hp : p.Prime) (hshort : k - i < p) :
    Nat.gcd (n - k) (k - i) = Nat.gcd a (k - i) := by
  apply gcd_transfer hi.le hk hfac
  exact (Nat.coprime_of_lt_prime (by omega) hshort hp).symm

/-- A prime cofactor of a tight source shift cannot divide a failing later
    predecessor, even beyond the range where the two shifts differ by less than p. -/
theorem failing_shift_avoids_prime {n i k a p : ℕ} (hi : i < k) (hk : k < n)
    (hfac : n - i = a * p) (hp : p.Prime) (hlarge : 2 * a ≤ p)
    (hfail : k + 2 < (n - k).divisors.card) : ¬p ∣ n - k := by
  intro h
  obtain ⟨b, hb⟩ := h
  have hbp : b * p = n - k := by simpa [Nat.mul_comm] using hb.symm
  have hab : b < a := by
    have : b * p < a * p := by rw [hbp, ← hfac]; omega
    exact (Nat.mul_lt_mul_right hp.pos).mp this
  have hbpos : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    rw [this, Nat.zero_mul] at hbp
    omega
  have hcop : b.Coprime p := (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [hp.ne_one, Ne.symm hp.ne_one]
  rw [← hbp, hcop.card_divisors_mul, hcard] at hfail
  have hbase := Nat.card_divisors_le_self b
  have hpi : p ∣ n - i := by rw [hfac]; exact dvd_mul_left p a
  have hdiff := Nat.dvd_sub hpi (show p ∣ n - k from ⟨b, hb⟩)
  have htranslate : n - i - (n - k) = k - i := by omega
  rw [htranslate] at hdiff
  have hpk := Nat.le_of_dvd (show 0 < k - i by omega) hdiff
  omega

end Erdos647CrossShift

#print axioms Erdos647CrossShift.divisor_transfer
#print axioms Erdos647CrossShift.gcd_transfer
#print axioms Erdos647CrossShift.gcd_transfer_short
#print axioms Erdos647CrossShift.failing_shift_avoids_prime

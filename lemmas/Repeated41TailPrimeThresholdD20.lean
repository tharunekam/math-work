import Repeated41TailRootScanD20
import Repeated41TailOrdinaryScanD20
import Repeated41TailOrdinaryOrderD20
import Repeated41TailWingPrimeSupportD20

namespace Repeated41TailPrimeThresholdD20

set_option exponentiation.threshold 5400
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open Repeated41Tail1913Structure Repeated41TailWingArithmeticD20 Repeated41TailWingPrimeSupportD20

private theorem after_scan {s d p : ℕ} (hlarge : 15 < p) (factor : p ∣ 4 ^ d + 1)
    (progression : s ∣ p - 1)
    (scan : ∀ k, 1 ≤ k → k ≤ 100000 → ¬(s * k + 1) ∣ 4 ^ d + 1) :
    s * 100001 + 1 ≤ p := by
  obtain ⟨k, hk⟩ := progression
  have eq : p = s * k + 1 := by omega
  have positive : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at eq
    omega
  have past : 100001 ≤ k := by
    by_contra! h
    exact (scan k positive (by omega)) (eq ▸ factor)
  rw [eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left s past) 1

/-- Every prime divisor above 15, with no ordinary-support assumption. -/
theorem root_lower_bound (d p : ℕ) (which : d = 2657 ∨ d = 2659)
    (prime : p.Prime) (hlarge : 15 < p) (factor : p ∣ 4 ^ d + 1) :
    4 * d * 100001 + 1 ≤ p :=
  after_scan hlarge factor
    (Repeated41TailRootOrderD20.four_mul_dvd_prime_sub_one d p which prime hlarge factor)
    (fun _ => Repeated41TailRootScanD20.no_small_step which)

/-- Every ordinary prime divisor above 15 satisfies the larger progression bound. -/
theorem ordinary_lower_bound {u : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (d p : ℕ) (which : d = 2657 ∨ d = 2659) (prime : p.Prime) (hlarge : 15 < p)
    (ho : ordinary p) (factor : p ∣ 4 ^ d + 1) :
    12 * d * 100001 + 1 ≤ p :=
  after_scan hlarge factor
    (Repeated41TailOrdinaryOrderD20.twelve_mul_dvd_prime_sub_one laws d p which prime hlarge ho factor)
    (fun _ => Repeated41TailOrdinaryScanD20.no_small_step which)

/-- The only prime divisor at most 15 is 5. -/
private theorem five_of_small (d p : ℕ) (which : d = 2657 ∨ d = 2659)
    (prime : p.Prime) (small : p ≤ 15) (factor : p ∣ 4 ^ d + 1) : p = 5 := by
  have g : Nat.gcd (4 ^ d + 1) (Nat.factorial 15) = 5 := by
    rcases which with rfl | rfl <;> decide +kernel
  have h := Nat.dvd_gcd factor (Nat.dvd_factorial prime.pos small)
  rw [g] at h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with one | five
  · exact False.elim (prime.ne_one one)
  · exact five

/-- Apart from the anchor 5, every prime divisor exceeds the scanned range. -/
theorem five_or_root_bound (d p : ℕ) (which : d = 2657 ∨ d = 2659)
    (prime : p.Prime) (factor : p ∣ 4 ^ d + 1) : p = 5 ∨ 4 * d * 100001 + 1 ≤ p := by
  by_cases large : 15 < p
  · exact Or.inr (root_lower_bound d p which prime large factor)
  · exact Or.inl (five_of_small d p which prime (by omega) factor)

/-- The stronger bound applies to every ordinary prime divisor other than 5. -/
theorem five_or_ordinary_bound {u : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (d p : ℕ) (which : d = 2657 ∨ d = 2659) (prime : p.Prime) (ho : ordinary p)
    (factor : p ∣ 4 ^ d + 1) : p = 5 ∨ 12 * d * 100001 + 1 ≤ p := by
  by_cases large : 15 < p
  · exact Or.inr (ordinary_lower_bound laws d p which prime large ho factor)
  · exact Or.inl (five_of_small d p which prime (by omega) factor)

private theorem wing_primes {ordinary : ℕ → Prop} {u d a b : ℕ} (laws : Laws u ordinary)
    (which : d = 2657 ∨ d = 2659) (h : OrdinaryWings ordinary a b)
    (factors : 5 * a * b = 4 ^ d + 1) (clean : Nat.Coprime (a * b) (Nat.factorial 15)) :
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ ∀ p ∈ S,
      p.Prime ∧ ordinary p ∧ p ∣ 4 ^ d + 1 ∧ 12 * d ∣ p - 1 ∧
      12 * d * 100001 + 1 ≤ p := by
  refine ⟨a.primeFactors ∪ b.primeFactors, ?_, ?_⟩
  · have ha := Finset.one_lt_card_iff_nontrivial.mpr h.1
    have hb := Finset.one_lt_card_iff_nontrivial.mpr h.2.1
    rw [Finset.card_union_of_disjoint h.2.2.1]
    omega
  · intro p member
    have ho := h.2.2.2 p member
    have hp : p.Prime ∧ p ∣ a * b := by
      rcases Finset.mem_union.mp member with ha | hb
      · exact ⟨Nat.prime_of_mem_primeFactors ha, dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors ha) _⟩
      · exact ⟨Nat.prime_of_mem_primeFactors hb, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hb) _⟩
    have div : p ∣ 4 ^ d + 1 := by
      rw [← factors, Nat.mul_assoc]
      exact dvd_mul_of_dvd_right hp.2 _
    have hlarge : 15 < p := by
      by_contra! hsmall
      have one := Nat.dvd_gcd hp.2 (Nat.dvd_factorial hp.1.pos hsmall)
      rw [show Nat.gcd (a * b) (Nat.factorial 15) = 1 from clean] at one
      exact hp.1.not_dvd_one one
    exact ⟨hp.1, ho, div,
      Repeated41TailOrdinaryOrderD20.twelve_mul_dvd_prime_sub_one laws d p which hp.1 hlarge ho div,
      ordinary_lower_bound laws d p which hp.1 hlarge ho div⟩

/-- Support on 2657 forces four distinct ordinary primes at least 3,188,431,885. -/
theorem four_large_2657 {ordinary : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary) (hd : 2657 ∣ u) :
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ ∀ p ∈ S,
      p.Prime ∧ ordinary p ∧ p ∣ 4 ^ 2657 + 1 ∧ 31884 ∣ p - 1 ∧ 3188431885 ≤ p :=
  wing_primes laws (Or.inl rfl) (four_ordinary_2657 laws hd) components2657.1 (by decide +kernel)

/-- Support on 2659 forces four distinct ordinary primes at least 3,190,831,909. -/
theorem four_large_2659 {ordinary : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary) (hd : 2659 ∣ u) :
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ ∀ p ∈ S,
      p.Prime ∧ ordinary p ∧ p ∣ 4 ^ 2659 + 1 ∧ 31908 ∣ p - 1 ∧ 3190831909 ≤ p :=
  wing_primes laws (Or.inr rfl) (four_ordinary_2659 laws hd) components2659.1 (by decide +kernel)

#print axioms root_lower_bound
#print axioms ordinary_lower_bound
#print axioms five_or_root_bound
#print axioms five_or_ordinary_bound
#print axioms four_large_2657
#print axioms four_large_2659

end Repeated41TailPrimeThresholdD20

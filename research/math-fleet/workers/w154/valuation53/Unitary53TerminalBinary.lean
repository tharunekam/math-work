import Unitary53TerminalLedger

/-! Bounding the binary exponent by the number of terminal primes. The
shift by one accommodates every dyadic factor of a nonterminal successor. -/
namespace Unitary53TerminalBinary

open scoped BigOperators
open Unitary53TerminalPaths (ordinary terminals)

private def twoWeight (p : ℕ) := (p+1).factorization 2
private def height (p : ℕ) := Nat.log 2 (p-1)

private theorem edge {n p r : ℕ} (pm : p ∈ ordinary n) (rm : r ∈ ordinary n)
    (dv : r ∣ p+1) : twoWeight p + height r ≤ height p := by
  obtain ⟨pn, p2, _⟩ := Finset.mem_filter.mp pm
  obtain ⟨rn, r2, _⟩ := Finset.mem_filter.mp rm
  have prime := Nat.prime_of_mem_primeFactors pn
  have rprime := Nat.prime_of_mem_primeFactors rn
  have even : 2 ∣ p+1 := by
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two p2
    omega
  have positive : 1 ≤ twoWeight p :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp even
  have dyad : 2^(twoWeight p) ∣ p+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr le_rfl
  have both := (((Nat.coprime_primes Nat.prime_two rprime).mpr r2.symm).pow_left (twoWeight p)).mul_dvd_of_dvd_of_dvd dyad dv
  have cap := Nat.le_of_dvd (Nat.succ_pos p) both
  have two : 2 ≤ 2^(twoWeight p) :=
    one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
  have rpos := rprime.two_le
  have eq : 2^(twoWeight p)*(r-1) + 2^(twoWeight p) = 2^(twoWeight p)*r := by
    rw [← Nat.mul_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have drop : 2^(twoWeight p)*(r-1) ≤ p-1 := by omega
  unfold height
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega : r-1 ≠ 0))).trans drop

private theorem at_terminal {n p : ℕ} (pm : p ∈ ordinary n) : twoWeight p ≤ height p + 1 := by
  obtain ⟨pn, p2, _⟩ := Finset.mem_filter.mp pm
  have prime := Nat.prime_of_mem_primeFactors pn
  have min := prime.two_le
  have dv : 2^(twoWeight p) ∣ p+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr le_rfl
  have cap := Nat.le_of_dvd (Nat.succ_pos p) dv
  cases eu : twoWeight p with
  | zero => omega
  | succ j =>
    have boundPower : 2^(j+1) ≤ p+1 := by simpa only [eu] using cap
    rw [pow_succ] at boundPower
    have half : 2^j ≤ p-1 := by omega
    have kj := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) half
    change j+1 ≤ Nat.log 2 (p-1)+1
    omega

/-- If every ordinary prime is below a binary size bound, the binary exponent is
bounded by the terminal count times one plus the logarithmic size bound. -/
theorem terminal_count_bound {n B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (apos : 0 < padicValNat 2 n) (bounded : ∀ p ∈ ordinary n, p-1 ≤ 2^B) :
    padicValNat 2 n ≤ (terminals n).card*(B+1) := by
  have heights (p : ℕ) (hp : p ∈ ordinary n) : height p ≤ B := by
    calc height p ≤ Nat.log 2 (2^B) := Nat.log_mono_right (bounded p hp)
         _ = B := Nat.log_pow (by decide) _
  have tel := Unitary53TerminalPaths.weight_bound h unique twoWeight height B heights
    (fun _ pm _ rm dv => edge pm rm dv)
  have eqS : ordinary n = SeedForestUnitaryInput.simplePrimes n := by
    ext p
    simp only [ordinary, SeedForestUnitaryInput.simplePrimes, Finset.mem_filter, Finset.mem_erase]
    tauto
  have sumTwo : (∑ p ∈ ordinary n, twoWeight p) = padicValNat 2 n := by
    rw [eqS]
    exact SeedForestUnitaryInput.internal_two_total _ _ _ apos
      (fun _ hp => ((SeedForestUnitaryInput.mem_simple h.2.ne').mp hp).1)
      (fun _ hp => ((SeedForestUnitaryInput.mem_simple h.2.ne').mp hp).2.2.1)
      (SeedForestUnitaryInput.balance h unique)
  rw [sumTwo] at tel
  calc padicValNat 2 n ≤ _ := tel
       _ ≤ ∑ _p ∈ terminals n, (B+1) := by
         apply Finset.sum_le_sum
         intro p hp
         have pm : p ∈ ordinary n := (Finset.mem_filter.mp hp).1
         have size := at_terminal pm
         have cap := heights p pm
         omega
       _ = (terminals n).card*(B+1) := by simp [nsmul_eq_mul]

/-- Positive binary supply forces both the period divisor and a power of 53 in a. -/
theorem binary_prime_power {a j : ℕ} (apos : 0 < a)
    (supplied : j+1 ≤ (2^a+1).factorization 53) : 26*53^j ∣ a := by
  have prime : Nat.Prime 53 := by decide
  have dv := (prime.dvd_iff_one_le_factorization (Nat.succ_ne_zero (2^a))).mpr
    (show 1 ≤ (2^a+1).factorization 53 by omega)
  have rem := (SeedForestAllocation.first_seed_53_iff a).mp dv
  have period : 26 ∣ a := ⟨2*(a/52)+1, by omega⟩
  have bound := Unitary53TerminalLedger.binary_multiplicity a apos
  have power : 53^j ∣ a := (prime.pow_dvd_iff_le_factorization apos.ne').mpr (by omega)
  exact ((by decide : Nat.Coprime 26 53).pow_right j).mul_dvd_of_dvd_of_dvd period power

/-- The binary component supplies at most three copies below the first
possible exponent for four copies. -/
theorem small_binary_supply {a : ℕ} (apos : 0 < a) (small : a < 3870802) :
    (2^a+1).factorization 53 ≤ 3 := by
  by_contra! large
  have dv := binary_prime_power (j := 3) apos large
  have lower := Nat.le_of_dvd apos dv
  omega

end Unitary53TerminalBinary

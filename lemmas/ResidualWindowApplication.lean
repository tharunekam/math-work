import MixedWindow
import BinaryResidualCofactorProfile
import ResidualWindowGap

namespace ResidualWindowApplication

open MixedResidual ResidualWindowGap

/-- In the entire odd multiplier, these four primes are the only possible prime
divisors at most 4096. This contains no assertion that all four occur. -/
theorem prime_divisors_through_4096 {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : r.Prime) (hd : r ∣ m) (hi : r ≤ 4096) :
    r = 3 ∨ r = 2657 ∨ r = 2659 ∨ r = 3761 := by
  have hb := (Nat.factorization_def n Nat.prime_two).trans binary
  exact prime_support (BinarySmallResidues.small_prime_eq_three h only hb om hp hd)
    (BinaryDivisorResidues.prime_residue h only hb om hp hd)
    (BinaryLeastPrime53.finite_alternatives_unconditional h only binary om hp hd hi)
    (fun lo res => List.mem_singleton.mp (possible_single h only hb om hp hd lo hi res))

/-- Once the 2659 divisor is ruled out, the small-prime list contracts to
three values without rerunning either finite certificate. -/
theorem prime_divisors_without_2659 {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : r.Prime) (hd : r ∣ m) (hi : r ≤ 4096) (no : ¬ 2659 ∣ m) :
    r = 3 ∨ r = 2657 ∨ r = 3761 := by
  rcases prime_divisors_through_4096 h only binary om hp hd hi with a | b | c | d
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact (no (c ▸ hd)).elim
  · exact Or.inr (Or.inr d)

variable {n m p k : ℕ}

/-- Branch-specific prime profile after the finite exclusions. -/
theorem cofactor_prime_window (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) : PrimeWindow p k := by
  have hb := (Nat.factorization_def n Nat.prime_two).trans binary
  have old := BinaryResidualCofactorProfile.cofactor_profile h only binary om hp hm
  apply combine old.2.1
  intro r prime dvd lo hi res
  rcases hp with rfl | rfl
  · exact ⟨rfl, List.mem_singleton.mp (possible_2657 h only hb om hm prime dvd lo hi res)⟩
  · exact (List.not_mem_nil (possible_3761 h only hb om hm prime dvd lo hi res)).elim

private theorem pos_cofactor (om : Odd m) (hm : m = p*k) : 0 < k := by
  obtain ⟨j,hj⟩ := om
  by_cases hk : k = 0
  · rw [hk, Nat.mul_zero] at hm
    omega
  · omega

/-- The binary valuation has one small value for p=3761 and two for p=2657. -/
theorem binary_alternatives (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) :
    (p = 2657 ∧ (padicValNat 2 n = 5314 ∨ padicValNat 2 n = 14129926 ∨
      21782086 ≤ padicValNat 2 n)) ∨
    (p = 3761 ∧ (padicValNat 2 n = 7522 ∨ 30832678 ≤ padicValNat 2 n)) := by
  have w := cofactor_prime_window h only binary om hp hm
  have pos := pos_cofactor om hm
  rw [hm] at binary
  rcases hp with rfl | rfl
  · exact Or.inl ⟨rfl, valuation_2657 binary pos w⟩
  · exact Or.inr ⟨rfl, valuation_3761 binary pos w⟩

/-- Any residual 2659 occurs exactly once. Its complementary cofactor is
either one or has least prime factor at least 4099. -/
theorem exceptional_alternatives (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) (hd : 2659 ∣ k) :
    p = 2657 ∧ (k = 2659 ∨ ∃ t : ℕ, k = 2659*t ∧
      4099 ≤ t.minFac ∧ 4099 ≤ t ∧ 10899241 ≤ k) := by
  have hb := (Nat.factorization_def n Nat.prime_two).trans binary
  have km : k ∣ m := hm ▸ dvd_mul_left k p
  exact exceptional_gap (pos_cofactor om hm) (cofactor_prime_window h only binary om hp hm) hd
    (fun sq => square_2659 h only hb om (sq.trans km))

/-- The exhaustive cofactor alternatives keep the isolated factor 2659
separate from products of 2659 with a complementary large-prime cofactor. -/
theorem cofactor_cases (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) : k = 1 ∨ (4099 ≤ k.minFac ∧ 4099 ≤ k) ∨
      (p = 2657 ∧ (k = 2659 ∨ ∃ t : ℕ, k = 2659*t ∧
        4099 ≤ t.minFac ∧ 4099 ≤ t ∧ 10899241 ≤ k)) := by
  by_cases hd : 2659 ∣ k
  · exact Or.inr (Or.inr (exceptional_alternatives h only binary om hp hm hd))
  · have split := no_exception (pos_cofactor om hm) (cofactor_prime_window h only binary om hp hm)
      (fun ex => hd ex.2)
    exact split.elim Or.inl (fun high => Or.inr (Or.inl high))

/-- The isolated exceptional binary valuation is followed by a larger gap
when the prime 2659 actually divides the residual cofactor. -/
theorem exceptional_binary (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) (hd : 2659 ∣ k) :
    p = 2657 ∧ (padicValNat 2 n = 14129926 ∨ 57918566674 ≤ padicValNat 2 n) := by
  obtain ⟨rfl, split⟩ := exceptional_alternatives h only binary om hp hm hd
  refine ⟨rfl, ?_⟩
  rcases split with small | ⟨_,_,_,_,big⟩ <;> omega

/-- With the exceptional mixed index excluded, both distinguished branches
satisfy the same least-prime gap and binary valuation alternative. -/
theorem cofactor_without_exception (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) (no : ¬ (p = 2657 ∧ 2659 ∣ k)) :
    (k = 1 ∨ (4099 ≤ k.minFac ∧ 4099 ≤ k)) ∧
      (padicValNat 2 n = 2*p ∨ 2*(p*4099) ≤ padicValNat 2 n) := by
  have split := no_exception (pos_cofactor om hm) (cofactor_prime_window h only binary om hp hm) no
  refine ⟨split, ?_⟩
  rw [hm] at binary
  rcases split with rfl | ⟨_, bound⟩
  · exact Or.inl (by simpa using binary)
  · rw [binary]
    exact Or.inr (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p bound))

end ResidualWindowApplication

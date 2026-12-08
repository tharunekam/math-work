import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factors
import SectorSuccessor53

/-! A prime divisor in a sufficiently small sector of the 53-component
has an odd successor prime different from 53. -/

namespace UnitarySmallSectorSuccessor

/-- Multiplicative order at the odd prime gives the dyadic stride. -/
theorem stride_dvd {k d p : ℕ} (prime : p.Prime) (odd_prime : p ≠ 2)
    (seed : p ∣ 53^(2^(k+2)*d)+1) : 2^(k+3) ∣ p-1 := by
  have form : (53^d : ℕ)^(2^(k+2)) = 53^(2^(k+2)*d) := by
    rw [← Nat.pow_mul, Nat.mul_comm d]
  have divides : p ∣ (53^d : ℕ)^(2^(k+2))+1 := by simpa only [form] using seed
  obtain ⟨u, hu⟩ := Nat.pow_pow_add_primeFactors_one_lt prime odd_prime divides
  refine ⟨u, ?_⟩
  rw [hu]
  simp [Nat.mul_comm]

/-- Every odd prime seed satisfying the small-sector inequality has an
odd prime other than 53 dividing the odd half of its successor. -/
theorem exists_outside_prime {k d p : ℕ} (prime : p.Prime) (odd_prime : p ≠ 2)
    (size : 2^(4*d) < 53^(2^k)) (seed : p ∣ 53^(2^(k+2)*d)+1) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≠ 53 ∧ q ∣ (p+1)/2 := by
  have stride := stride_dvd prime odd_prime seed
  have eight : 8 ∣ 2^(k+3) := by
    refine ⟨2^k, ?_⟩
    rw [Nat.pow_add, Nat.mul_comm]
  obtain ⟨u, hu⟩ := eight.trans stride
  have lower := prime.two_le
  have twice : p+1 = 2*((p+1)/2) := by omega
  have nonzero : (p+1)/2 ≠ 0 := by omega
  by_contra none
  have only53 : ∀ {q : ℕ}, q.Prime → q ∣ (p+1)/2 → q = 53 := by
    intro q hq hd
    by_contra other
    have q2 : q ≠ 2 := by
      rintro rfl
      omega
    exact none ⟨q, hq, hq.odd_of_ne_two q2, other, hd⟩
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd nonzero only53
  exact SectorSuccessor53.not_pure stride size prime.one_lt seed
    (twice.trans (congrArg (fun v : ℕ => 2*v) pure))

end UnitarySmallSectorSuccessor

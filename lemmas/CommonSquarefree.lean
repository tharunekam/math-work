import OutsidePrimeBalance
import Mathlib.Data.Nat.Squarefree

/-! An odd divisor avoiding 53 is squarefree when 53 is the only repeated
odd prime. Applied to the common factor, compositeness gives two distinct seeds. -/

namespace CommonSquarefree

/-- A divisor avoiding the binary and repeated primes inherits squarefreeness. -/
theorem squarefree_divisor {n x : ℕ} (unique : OutsidePrimeBalance.Unique53 n)
    (divides : x ∣ n) (odd : ¬ 2 ∣ x) (away : ¬ 53 ∣ x) : Squarefree x := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p prime square
  have px : p ∣ x := (dvd_mul_right p p).trans square
  have p2 : p ≠ 2 := fun eq => odd (eq ▸ px)
  have p53 : p = 53 := (unique p).mp ⟨prime, p2, by simpa only [pow_two] using square.trans divides⟩
  exact away (p53 ▸ px)

/-- A squarefree composite integer greater than one has two different prime divisors. -/
theorem distinct_prime_divisors {x : ℕ} (large : 1 < x) (sf : Squarefree x)
    (composite : ¬ x.Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ q ∣ x := by
  obtain ⟨p, prime, dp⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  obtain ⟨m, hm⟩ := dp
  have hm1 : m ≠ 1 := by
    intro eq
    apply composite
    simpa only [hm, eq, mul_one] using prime
  obtain ⟨q, prime', dq⟩ := Nat.exists_prime_and_dvd hm1
  have ne : p ≠ q := by
    rintro rfl
    apply Nat.squarefree_iff_prime_squarefree.mp sf p prime
    rw [hm]
    exact Nat.mul_dvd_mul_left p dq
  exact ⟨p, q, prime, prime', ne, ⟨m, hm⟩, hm ▸ Nat.dvd_mul_left_of_dvd dq p⟩

private theorem common_properties (k : ℕ) :
    1 < (53^(2^k)+1)/2 ∧ ¬ 2 ∣ (53^(2^k)+1)/2 ∧ ¬ 53 ∣ (53^(2^k)+1)/2 := by
  have epos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  have lower : (53:ℕ)^1 ≤ 53^(2^k) := Nat.pow_le_pow_right (by decide) epos
  rw [pow_one] at lower
  have mod4 := Nat.ModEq.pow (2^k) (show (53:ℕ) ≡ 1 [MOD 4] by decide)
  rw [one_pow] at mod4
  change 53^(2^k)%4 = 1 at mod4
  have mod53 := Nat.ModEq.pow (2^k) (show (53:ℕ) ≡ 0 [MOD 53] by decide)
  rw [zero_pow (by omega : (2:ℕ)^k ≠ 0)] at mod53
  change 53^(2^k)%53 = 0 at mod53
  omega

/-- Every common factor dividing `n` is squarefree, at every dyadic level. -/
theorem common_squarefree {n k : ℕ} (unique : OutsidePrimeBalance.Unique53 n)
    (divides : (53^(2^k)+1)/2 ∣ n) : Squarefree ((53^(2^k)+1)/2) :=
  squarefree_divisor unique divides (common_properties k).2.1 (common_properties k).2.2

/-- Once the common factor is shown composite, it supplies two distinct primes. -/
theorem common_distinct_primes {n k : ℕ} (unique : OutsidePrimeBalance.Unique53 n)
    (divides : (53^(2^k)+1)/2 ∣ n) (composite : ¬ ((53^(2^k)+1)/2).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ (53^(2^k)+1)/2 ∧ q ∣ (53^(2^k)+1)/2 :=
  distinct_prime_divisors (common_properties k).1 (common_squarefree unique divides) composite

end CommonSquarefree

import SquareCertificate

namespace SunA154258.FullWitnessCertificate

abbrev Triple := ℕ × ℕ × ℕ

/-- An original A154258 witness, in the order (prime, ordinary index, squared index). -/
def Witness (n : ℕ) (w : Triple) : Prop :=
  w.1.Prime ∧ Odd w.1 ∧ 1 < w.2.1 ∧ 1 < w.2.2 ∧
    (Odd (Nat.fib w.2.1) ∨ Odd (Nat.fib w.2.2)) ∧
    w.1 + Nat.fib w.2.1 + Nat.fib w.2.2 ^ 2 = n

abbrev rowValid (n : ℕ) (w : Triple) : Prop :=
  w.1 % 2 = 1 ∧ 1 < w.2.1 ∧ 1 < w.2.2 ∧
    (Nat.fastFib w.2.1 % 2 = 1 ∨ Nat.fastFib w.2.2 % 2 = 1) ∧
    w.1 + Nat.fastFib w.2.1 + Nat.fastFib w.2.2 ^ 2 = n

/-- Every eligible cell either has a proper divisor or occurs in the witness list. -/
abbrev cell (n i j d : ℕ) (listed : List Triple) : Prop :=
  let a := Nat.fastFib i
  let b := Nat.fastFib j
  let p := n - (a + b ^ 2)
  (1 < i ∧ 1 < j ∧ 2 < p ∧ p % 2 = 1 ∧ (a % 2 = 1 ∨ b % 2 = 1)) →
    (1 < d ∧ d < p ∧ p % d = 0) ∨ (p, i, j) ∈ listed

/-- Finite Fibonacci bounds, proper divisors and primality proofs determine all witnesses. -/
theorem full_witness_iff (n I J : ℕ) (listed : List Triple) (divisors : Array ℕ)
    (iBound : n < Nat.fastFib I) (jBound : n < Nat.fastFib J ^ 2)
    (coverage : ∀ i : Fin I, ∀ j : Fin J,
      cell n i.val j.val (divisors[i.val * J + j.val]?.getD 0) listed)
    (primes : listed.Forall (fun w => w.1.Prime))
    (valid : listed.all (fun w => decide (rowValid n w)) = true) (p i j : ℕ) :
    Witness n (p, i, j) ↔ (p, i, j) ∈ listed := by
  constructor
  · rintro ⟨hp, oddP, hi, hj, parity, eq⟩
    change p + Nat.fib i + Nat.fib j ^ 2 = n at eq
    rw [Nat.fastFib_eq] at iBound jBound
    have ii : i < I := by
      by_contra! ii
      have mono := Nat.fib_mono ii
      omega
    have jj : j < J := by
      by_contra! jj
      have mono := Nat.pow_le_pow_left (Nat.fib_mono jj) 2
      omega
    have residual : n - (Nat.fib i + Nat.fib j ^ 2) = p := by omega
    have check := coverage ⟨i, ii⟩ ⟨j, jj⟩
    change cell n i j _ listed at check
    simp only [cell, Nat.fastFib_eq, residual] at check
    have primeBound : 2 ≤ p := hp.two_le
    have oddRem : p % 2 = 1 := Nat.odd_iff.mp oddP
    rcases check ⟨hi, hj, by omega, oddRem, parity.imp Nat.odd_iff.mp Nat.odd_iff.mp⟩ with factor | mem
    · obtain ⟨lo, up, rem⟩ := factor
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero rem) with one | same <;> omega
    · exact mem
  · intro mem
    have hp := List.forall_iff_forall_mem.mp primes (p, i, j) mem
    have data := of_decide_eq_true (List.all_eq_true.mp valid (p, i, j) mem)
    simp only [rowValid, Nat.fastFib_eq] at data
    obtain ⟨oddP, hi, hj, parity, eq⟩ := data
    exact ⟨hp, Nat.odd_iff.mpr oddP, hi, hj, parity.imp Nat.odd_iff.mpr Nat.odd_iff.mpr, eq⟩

#print axioms full_witness_iff
end SunA154258.FullWitnessCertificate

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace A154258.FiniteCertificate

/-- Obligations for a finite table. Cells only need a divisor when the residual could
be an odd prime, both indices are admissible, and the Fibonacci parity condition holds. -/
def Valid (n S T : ℕ) (table : List (List ℕ)) : Prop :=
  ∀ i : Fin S, ∀ j : Fin T, 1 < i.val → 1 < j.val →
    (Nat.fib i.val % 2 = 1 ∨ Nat.fib j.val % 2 = 1) →
    let r := n - (Nat.fib i.val + Nat.fib j.val ^ 2)
    let d := ((table[i.val]?).getD [])[j.val]?.getD 0
    3 ≤ r → r % 2 = 1 → 2 ≤ d ∧ d < r ∧ r % d = 0

theorem excludes_at {n S T : ℕ} {table : List (List ℕ)}
    (hS : n < Nat.fib S) (hT : n < Nat.fib T ^ 2) (cert : Valid n S T table) :
    ¬ ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
  rintro ⟨p, s, t, hp, ho, hs, ht, hpar, he⟩
  have hs' : s < S := by
    by_contra! h
    have := Nat.fib_mono h
    omega
  have ht' : t < T := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.fib_mono h) 2
    omega
  have hc := cert ⟨s, hs'⟩ ⟨t, ht'⟩ hs ht (hpar.imp Nat.odd_iff.mp Nat.odd_iff.mp)
  dsimp only at hc
  rw [show n - (Nat.fib s + Nat.fib t ^ 2) = p by omega] at hc
  obtain ⟨hd, hlt, hmod⟩ := hc (hp.odd_iff.mp ho) (Nat.odd_iff.mp ho)
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hd hlt hp

theorem refutes_of_certificate {n S T : ℕ} {table : List (List ℕ)}
    (hn : 5 ≤ n) (hS : n < Nat.fib S) (hT : n < Nat.fib T ^ 2)
    (cert : Valid n S T table) :
    ¬ (∀ m : ℕ, 5 ≤ m → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = m) :=
  fun hall => excludes_at hS hT cert (hall n hn)

end A154258.FiniteCertificate

/- The numerical certificate works below the domain as an isolated check. -/
example : ¬ ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 4 := by
  apply A154258.FiniteCertificate.excludes_at (S := 5) (T := 4) (table := [])
  · decide
  · decide
  · unfold A154258.FiniteCertificate.Valid
    decide

example : ¬ 5 ≤ 4 := by decide

#print axioms A154258.FiniteCertificate.excludes_at
#print axioms A154258.FiniteCertificate.refutes_of_certificate

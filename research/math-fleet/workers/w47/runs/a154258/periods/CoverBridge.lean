module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.ModEq

public section

namespace A154258.Cover

/-- Every admissible shift is excluded modulo at least one prime divisor of M.
Including 2 allows the certificate to discard shifts of the wrong parity. -/
def Covers (M r : ℕ) : Prop :=
  ∀ s t : ℕ, 1 < s → 1 < t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ r ≡ Nat.fib s + Nat.fib t^2 [MOD q]

theorem prime_term_mem {r M n p s t : ℕ} (hM : M ≠ 0) (hc : Covers M r)
    (hn : n ≡ r [MOD M]) (hp : p.Prime) (hs : 1 < s) (ht : 1 < t)
    (ho : Odd (Nat.fib s) ∨ Odd (Nat.fib t)) (he : p + Nat.fib s + Nat.fib t^2 = n) :
    p ∈ M.primeFactors := by
  obtain ⟨q, hq, hqM, hres⟩ := hc s t hs ht ho
  have hh := ((hn.of_dvd hqM).trans hres)
  rw [← he, Nat.add_assoc] at hh
  have hz : p ≡ 0 [MOD q] := Nat.ModEq.add_right_cancel' (Nat.fib s + Nat.fib t^2)
    (by simpa only [Nat.zero_add] using hh)
  rcases (Nat.dvd_prime hp).mp (Nat.modEq_zero_iff_dvd.mp hz) with h | h
  · exact (hq.ne_one h).elim
  · exact Nat.mem_primeFactors.mpr ⟨hp, h ▸ hqM, hM⟩

#print axioms prime_term_mem
end A154258.Cover

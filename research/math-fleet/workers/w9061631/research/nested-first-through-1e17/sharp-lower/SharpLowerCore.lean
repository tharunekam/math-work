import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Finset.NatDivisors
import ModularPowerBits

namespace Sierpinski.SharpLower

open scoped Pointwise

def possibleDivisors : List ℕ → Finset ℕ
  | [] => {1}
  | q :: qs => ({1,q} : Finset ℕ) * possibleDivisors qs

theorem possibleDivisors_exact (qs : List ℕ) (prime : ∀ q ∈ qs, q.Prime) :
    qs.prod.divisors = possibleDivisors qs := by
  induction qs with
  | nil => exact Nat.divisors_one
  | cons q qs ih =>
    have hq := prime q List.mem_cons_self
    have tail : ∀ t ∈ qs, t.Prime := fun t ht => prime t (List.mem_cons_of_mem q ht)
    simp only [List.prod_cons,Nat.divisors_mul,hq.divisors,ih tail,possibleDivisors]

theorem divisor_in_table {x d : ℕ} (qs : List ℕ) (prime : ∀ q ∈ qs, q.Prime)
    (factors : qs.prod = x) (pos : x ≠ 0) (divides : d ∣ x) :
    d ∈ possibleDivisors qs := by
  rw [← possibleDivisors_exact qs prime,factors]
  exact Nat.mem_divisors.mpr ⟨divides,pos⟩

theorem prime_in_factors {r : ℕ} (hr : r.Prime) (qs : List ℕ)
    (all : ∀ q ∈ qs, q.Prime) (hd : r ∣ qs.prod) : r ∈ qs := by
  induction qs with
  | nil =>
    have e : r=1 := Nat.dvd_one.mp hd
    exact False.elim (hr.ne_one e)
  | cons q qs ih =>
    rcases hr.dvd_mul.mp hd with h | h
    · have e : r=q := (Nat.prime_dvd_prime_iff_eq hr (all q List.mem_cons_self)).mp h
      exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem q (ih (fun t ht => all t (List.mem_cons_of_mem q ht)) h)

end Sierpinski.SharpLower

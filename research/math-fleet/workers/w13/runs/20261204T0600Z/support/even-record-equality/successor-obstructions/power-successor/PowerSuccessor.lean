module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Candidate formalization of the elementary prime-count transfer.
The primitive divisor existence input is deliberately NOT asserted here.
This file has not yet been compiled. Not a proof of the root. -/

@[expose] public section
namespace W13PowerSuccessor

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

abbrev StrictBefore (r : ℕ) : Prop :=
  ∀ m : ℕ, m < r → m+m.divisors.card < r+r.divisors.card

theorem tau_ge_of_prime_count {m d : ℕ} (hm : m ≠ 0)
    (h : d ≤ m.primeFactors.card) : 2^d ≤ m.divisors.card := by
  apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans
  rw [Nat.card_divisors hm]
  calc
    2^m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p+1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hn : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      omega

theorem prime_count_of_injection {m : ℕ} (hm : m ≠ 0)
    (D : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (↑D : Set ℕ))
    (hdiv : ∀ d ∈ D, (f d).Prime ∧ f d ∣ m) :
    D.card ≤ m.primeFactors.card := by
  classical
  have hs : D.image f ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(hdiv d hd).1,(hdiv d hd).2,hm⟩
  have hc := Finset.card_le_card hs
  rwa [Finset.card_image_of_injOn hinj] at hc

/-- A successor r+a below the intended endpoint overtakes the score. -/
theorem no_good_of_successor_prime_count {n r a d : ℕ}
    (ha : 0<a) (hwithin : r+a<n)
    (heq : r+r.divisors.card=n+2)
    (hcount : d≤(r+a).primeFactors.card)
    (hmargin : r.divisors.card<a+2^d)
    (pass : ShiftPass n) : False := by
  have ht := tau_ge_of_prime_count (m:=r+a) (by omega) hcount
  have hu := pass (n-(r+a)) (by omega) (by omega)
  have hsub : n-(n-(r+a))=r+a := by omega
  rw [hsub] at hu
  omega

/-- The preceding index r-a reaches or exceeds the alleged strict record. -/
theorem no_strict_of_predecessor_prime_count {r a d : ℕ}
    (ha : 0<a) (har : a<r)
    (hcount : d≤(r-a).primeFactors.card)
    (hmargin : r.divisors.card+a≤2^d)
    (hstrict : StrictBefore r) : False := by
  have ht := tau_ge_of_prime_count (m:=r-a) (by omega) hcount
  have hu := hstrict (r-a) (by omega)
  omega

#print axioms tau_ge_of_prime_count
#print axioms prime_count_of_injection
#print axioms no_good_of_successor_prime_count
#print axioms no_strict_of_predecessor_prime_count

end W13PowerSuccessor

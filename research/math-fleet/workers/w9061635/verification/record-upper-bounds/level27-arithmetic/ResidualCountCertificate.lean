import PrimePrefixCompletion

namespace WilsonCRT
open Finset

/-- Removing any powers of known primes can displace only those distinct
primes from the support. Neither the positivity nor the maximality of their
exponents has to be established to certify a strict upper count. -/
theorem prime_mem_of_dvd_prime_powers {p : ℕ} (pp : p.Prime) (e : ℕ → ℕ)
    (S : Finset ℕ) (pr : ∀ q ∈ S,q.Prime)
    (dvd : p ∣ ∏ q ∈ S,q^(e q)) : p∈S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (pp.not_dvd_one (by simpa using dvd))
  | @insert q S outside ih =>
    rw [Finset.prod_insert outside] at dvd
    rcases pp.dvd_mul.mp dvd with first | rest
    · have pq := (Nat.prime_dvd_prime_iff_eq pp (pr q (mem_insert_self _ _))).mp (pp.dvd_of_dvd_pow first)
      exact mem_insert.mpr (Or.inl pq)
    · exact mem_insert.mpr (Or.inr (ih (fun a ha => pr a (mem_insert_of_mem ha)) rest))

/-- A prime-count rejection certificate has a finite list of known prime
powers and a residual R. A division check rules out every prime through lo
in R. The next n−|S| distinct larger primes already exceed R. -/
theorem too_few_of_residual {N R lo hi n : ℕ} (posR : 0<R)
    (S : Finset ℕ) (e : ℕ → ℕ) (pr : ∀ p ∈ S,p.Prime)
    (factor : N=(∏ p ∈ S,p^(e p))*R)
    (away : ∀ p ∈ primesThrough lo,¬p ∣ R) (order : lo≤hi)
    (size : (primesThrough hi \ primesThrough lo).card+S.card=n)
    (small : R<∏ p ∈ primesThrough hi \ primesThrough lo,p) :
    N.primeFactors.card<n := by
  classical
  have sub : N.primeFactors ⊆ S∪R.primeFactors := by
    intro p hp
    obtain ⟨pp,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [factor] at dvd
    rcases pp.dvd_mul.mp dvd with first | last
    · exact mem_union.mpr (Or.inl (prime_mem_of_dvd_prime_powers pp e S pr first))
    · exact mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨pp,last,Nat.ne_of_gt posR⟩))
  have upper : N.primeFactors.card ≤ S.card+R.primeFactors.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have none : R.primeFactors ∩ primesThrough lo=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hr,hf⟩ := Finset.mem_inter.mp hp
    exact away p hf (Nat.mem_primeFactors.mp hr).2.1
  by_contra! many
  let needed := (primesThrough hi\primesThrough lo).card
  have enough : needed ≤ R.primeFactors.card := by dsimp [needed]; omega
  have count : (primesThrough hi\primesThrough lo).card+
      (R.primeFactors∩primesThrough lo).card=needed := by simp [none,needed]
  have bound := prime_intersection_completion posR enough order count
  rw [none,Finset.prod_empty,Nat.one_mul] at bound
  exact (Nat.not_lt_of_ge bound) small

#print axioms prime_mem_of_dvd_prime_powers
#print axioms too_few_of_residual
end WilsonCRT

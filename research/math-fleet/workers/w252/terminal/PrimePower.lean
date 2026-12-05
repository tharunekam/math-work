import Mathlib.Data.Nat.Factorization.PrimePow

namespace OMA.E373Smooth

/-- Coprime consecutive integers supported on three primes cannot both have
two distinct prime factors. Both integers exceed one, so a singleton support
gives a positive power of a prime. -/
theorem neighbour_power {n : ℕ} (hn : 16 < n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n * (n - 1) → q ≤ 5) :
    IsPrimePow n ∨ IsPrimePow (n - 1) := by
  have hc : n.Coprime (n-1) :=
    (Nat.coprime_self_sub_right (by omega : 1≤n)).mpr n.coprime_one_right
  have small : ∀ x : Fin 6, x.val.Prime → x.val ∈ ({2,3,5} : Finset ℕ) := by
    decide +kernel
  have sub : n.primeFactors ∪ (n-1).primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
    intro q hq
    have facts : q.Prime ∧ q ∣ n*(n-1) := by
      rcases Finset.mem_union.mp hq with left | right
      · exact ⟨Nat.prime_of_mem_primeFactors left,
          Nat.dvd_trans (Nat.dvd_of_mem_primeFactors left) (Nat.dvd_mul_right _ _)⟩
      · exact ⟨Nat.prime_of_mem_primeFactors right,
          Nat.dvd_trans (Nat.dvd_of_mem_primeFactors right) (Nat.dvd_mul_left _ _)⟩
    have h := hs q facts.1 facts.2
    exact small ⟨q,by omega⟩ facts.1
  have total := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hc.disjoint_primeFactors] at total
  have size : ({2,3,5} : Finset ℕ).card=3 := by decide +kernel
  rw [size] at total
  have left : 0<n.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have right : 0<(n-1).primeFactors.card := Finset.card_pos.mpr
    (Nat.nonempty_primeFactors.mpr (by omega))
  rw [isPrimePow_iff_card_primeFactors_eq_one, isPrimePow_iff_card_primeFactors_eq_one]
  omega

#print axioms neighbour_power
end OMA.E373Smooth

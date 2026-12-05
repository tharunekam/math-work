module

public import Positive
import all Positive
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace A154258.FactorBridge

/-- Every choice of at most k odd primes and one residue at each prime misses a shift. -/
def AvoidsCovers (U : Finset ℕ) (k : ℕ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ Odd p) → Q.card ≤ k →
    ∀ a : ℕ → ℕ, ∃ u ∈ U, ∀ p ∈ Q, ¬ u ≡ a p [MOD p]

/-- The least prime factors of a finite collection of positive odd differences. -/
def factors (U : Finset ℕ) (n : ℕ) : Finset ℕ :=
  U.image fun u => (n - u).minFac

private theorem factors_odd_prime {U : Finset ℕ} {n : ℕ}
    (hroom : ∀ u ∈ U, u + 3 ≤ n ∧ (n - u) % 2 = 1) :
    ∀ p ∈ factors U n, p.Prime ∧ Odd p := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hr,ho⟩ := hroom u hu
  have prime := Nat.minFac_prime (n := n-u) (by omega)
  refine ⟨prime, prime.odd_of_ne_two ?_⟩
  intro he
  have hd := Nat.minFac_dvd (n-u)
  rw [he] at hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  omega

/-- An uncovered finite shift family forces distinct least prime factors at each input. -/
theorem lt_factors_card {U : Finset ℕ} {k n : ℕ} (h : AvoidsCovers U k)
    (hroom : ∀ u ∈ U, u + 3 ≤ n ∧ (n - u) % 2 = 1) : k < (factors U n).card := by
  by_contra! hc
  obtain ⟨u,hu,escape⟩ := h (factors U n) (factors_odd_prime hroom) hc (fun _ => n)
  have mem : (n-u).minFac ∈ factors U n := Finset.mem_image_of_mem _ hu
  have le : u ≤ n := by have := (hroom u hu).1; omega
  exact escape _ mem ((Nat.modEq_iff_dvd' le).mpr (Nat.minFac_dvd (n-u)))

/-- If the composite residuals have too few different least factors, a prime remains. -/
theorem prime_residual {U : Finset ℕ} {k n : ℕ} (h : AvoidsCovers U k)
    (hroom : ∀ u ∈ U, u + 3 ≤ n ∧ (n - u) % 2 = 1)
    (hsmall : (factors (U.filter fun u => ¬ (n-u).Prime) n).card ≤ k) :
    ∃ u ∈ U, (n-u).Prime := by
  by_contra hn
  have hc : ∀ u ∈ U, ¬ (n-u).Prime := fun u hu hp => hn ⟨u,hu,hp⟩
  have he : (U.filter fun u => ¬ (n-u).Prime) = U := Finset.filter_eq_self.mpr hc
  rw [he] at hsmall
  exact (Nat.not_lt_of_ge hsmall) (lt_factors_card h hroom)

/-- The finite least-factor criterion supplies an exact witness for Sun's predicate. -/
theorem represented {U : Finset ℕ} {k n : ℕ} (h : AvoidsCovers U k)
    (hroom : ∀ u ∈ U, u + 3 ≤ n ∧ (n - u) % 2 = 1)
    (hshift : ∀ u ∈ U, ∃ s t : ℕ, 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 = u)
    (hsmall : (factors (U.filter fun u => ¬ (n-u).Prime) n).card ≤ k) :
    A154258.Rep n := by
  obtain ⟨u,hu,hp⟩ := prime_residual h hroom hsmall
  obtain ⟨s,t,hs,ht,ho,he⟩ := hshift u hu
  obtain ⟨hle,hodd⟩ := hroom u hu
  exact ⟨n-u,s,t,hp,Nat.odd_iff.mpr hodd,hs,ht,ho,by omega⟩

end A154258.FactorBridge

#print axioms A154258.FactorBridge.lt_factors_card
#print axioms A154258.FactorBridge.prime_residual
#print axioms A154258.FactorBridge.represented

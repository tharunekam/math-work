import LeastAdditionalPrime
import FlexiblePrefixCompletion

namespace WilsonCRT
open Finset

/-- A completion-product bound closes the entire tail of possible next primes. -/
theorem least_additional_prime_le_of_completion {N cap k lo cut hi : ℕ}
    (positive : 0<N) (bounded : N≤cap) (many : k≤N.primeFactors.card)
    (few : (N.primeFactors∩primesThrough lo).card<k)
    (order : lo≤cut) (tailOrder : cut≤hi)
    (tailCard : (primesThrough hi\primesThrough cut).card =
      k-(N.primeFactors∩primesThrough lo).card)
    (tailMass : cap <
      (∏q∈N.primeFactors∩primesThrough lo,q) *
        (∏q∈primesThrough hi\primesThrough cut,q)) :
    ∃p : ℕ, p.Prime ∧ lo<p ∧ p≤cut ∧ p∣N ∧
      N.primeFactors∩primesThrough (p-1)=N.primeFactors∩primesThrough lo ∧
      N.primeFactors∩primesThrough p=insert p (N.primeFactors∩primesThrough lo) ∧
      (N.primeFactors∩primesThrough p).card =
        (N.primeFactors∩primesThrough lo).card+1 := by
  classical
  obtain ⟨p,prime,above,divides,before,atPrime,card⟩ := least_additional_prime many few
  have small : p≤cut := by
    by_contra! later
    have prefix : N.primeFactors∩primesThrough cut =
        N.primeFactors∩primesThrough lo := by
      ext q
      constructor
      · intro member
        obtain ⟨factor,range⟩ := mem_inter.mp member
        have qsmall := mem_range.mp (mem_filter.mp range).1
        have qprime : q.Prime := (Nat.mem_primeFactors.mp factor).1
        have previous : q∈N.primeFactors∩primesThrough (p-1) :=
          mem_inter.mpr ⟨factor,mem_filter.mpr ⟨mem_range.mpr (by omega),qprime⟩⟩
        rwa [before] at previous
      · intro member
        obtain ⟨factor,range⟩ := mem_inter.mp member
        have qsmall := mem_range.mp (mem_filter.mp range).1
        have qprime : q.Prime := (Nat.mem_primeFactors.mp factor).1
        exact mem_inter.mpr
          ⟨factor,mem_filter.mpr ⟨mem_range.mpr (by omega),qprime⟩⟩
    have cardAtCut : (primesThrough hi\primesThrough cut).card =
        k-(N.primeFactors∩primesThrough cut).card := by
      rw [prefix]
      exact tailCard
    have lower := prime_intersection_completion_all positive many tailOrder cardAtCut
    rw [prefix] at lower
    exact (Nat.not_lt_of_ge (lower.trans bounded)) tailMass
  exact ⟨p,prime,above,small,divides,before,atPrime,card⟩

/-- A finite family of next-prime checks proves the parent exact-prefix case. -/
theorem no_count_of_least_prime_children {k U lo cut hi : ℕ} (S : Finset ℕ)
    (few : S.card<k) (order : lo≤cut) (tailOrder : cut≤hi)
    (tailCard : (primesThrough hi\primesThrough cut).card=k-S.card)
    (tailMass : U*(U+1)<(∏q∈S,q)*(∏q∈primesThrough hi\primesThrough cut,q))
    (children : ∀p : ℕ, p.Prime → lo<p → p≤cut →
      ∀m : ℕ, 1≤m → m≤U →
        (m*(m+1)).primeFactors∩primesThrough p=insert p S →
        (m*(m+1)).primeFactors.card<k)
    {m : ℕ} (positive : 1≤m) (bounded : m≤U)
    (prefix : (m*(m+1)).primeFactors∩primesThrough lo=S) :
    (m*(m+1)).primeFactors.card<k := by
  classical
  by_contra! many
  have productPositive : 0<m*(m+1) := by positivity
  have productBound := Nat.mul_le_mul bounded (Nat.succ_le_succ bounded)
  have prefixFew : ((m*(m+1)).primeFactors∩primesThrough lo).card<k := by
    rwa [prefix]
  obtain ⟨p,prime,above,small,_,_,atPrime,_⟩ :=
    least_additional_prime_le_of_completion productPositive productBound many prefixFew
      order tailOrder (by rwa [prefix]) (by rwa [prefix])
  rw [prefix] at atPrime
  have excluded := children p prime above small m positive bounded atPrime
  omega

/-- The first exact prime prefix of every positive consecutive product is {2}. -/
theorem pronic_prefix_two {m : ℕ} (positive : 1≤m) :
    (m*(m+1)).primeFactors∩primesThrough 2={2} := by
  have divides : 2∣m*(m+1) := by
    have parity : m%2=0 ∨ (m+1)%2=0 := by omega
    rcases parity with left | right
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero left) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero right) _
  have nonzero : m*(m+1)≠0 := by positivity
  ext p
  constructor
  · intro member
    obtain ⟨factor,range⟩ := mem_inter.mp member
    have prime := (Nat.mem_primeFactors.mp factor).1
    have below := mem_range.mp (mem_filter.mp range).1
    have above := prime.two_le
    apply mem_singleton.mpr
    omega
  · intro member
    have equal := mem_singleton.mp member
    subst p
    exact mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,divides,nonzero⟩,
        mem_filter.mpr ⟨mem_range.mpr (by decide),Nat.prime_two⟩⟩

#print axioms least_additional_prime_le_of_completion
#print axioms no_count_of_least_prime_children
#print axioms pronic_prefix_two
end WilsonCRT

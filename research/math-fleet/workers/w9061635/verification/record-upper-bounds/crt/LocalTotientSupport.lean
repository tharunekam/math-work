import FixedPrimeSupport
import LocalCyclicBuckets
import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace WilsonCRT
open Finset OMA.S_oeis_a059958

/-- A fixed squarefree family costs its Euler totient in the pigeonhole
argument. The recovered primes need not divide the product at any given m. -/
theorem totient_support_witness {k : ℕ} (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B) (enough : (∏ p ∈ B, (p - 1)) ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ (k/(∏ p ∈ B, (p - 1)))*r ≤ (∏ p ∈ T,p)-1 ∧
      (T∪B).card=k+B.card ∧ (∀ p ∈ T∪B,p.Prime) ∧ (∏ p ∈ T∪B,p) ∣ r*(r+1) := by
  apply fixed_prime_witness hk T B size primeT primeB disjoint
  exact fun x inside => close_forward_moduli B (fun p hp => (primeB p hp).two_le)
    k ((∏ p ∈ T,p)-1) x inside enough

/-- This unconditional upper bound holds on every record index and for every
disjoint choice of two sets of primes. -/
theorem totient_record_product {k : ℕ} (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B) (enough : (∏ p ∈ B, (p - 1)) ≤ k) :
    (k/(∏ p ∈ B, (p - 1)))*a (k+B.card)+1 ≤ ∏ p ∈ T,p := by
  obtain ⟨r,pos,bound,card,prime,div⟩ :=
    totient_support_witness hk T B size primeT primeB disjoint enough
  have min := Record23.least_le pos (Record23.count_ge_of_prod_dvd pos (T∪B) prime card div)
  have mul := Nat.mul_le_mul_left (k/(∏ p ∈ B, (p - 1))) min
  have positive := Finset.prod_pos (fun p hp => (primeT p hp).pos)
  omega

theorem totient_cofactor_bound {k m q : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B) (enough : (∏ p ∈ B, (p - 1)) ≤ k)
    (factor : m*(m+1)=(∏ p ∈ T,p)*q)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) : (k/(∏ p ∈ B, (p - 1)))*q ≤ m :=
  cofactor_bound_of_short_witness hm T B primeT factor
    (totient_support_witness hk T B size primeT primeB disjoint enough) first

/-- Every pair of disjoint prime sets violating the cofactor restriction
already constructs the smaller positive witness demanded at that level. -/
theorem totient_earlier_of_large_cofactor {k m q : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (T B : Finset ℕ) (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime)
    (primeB : ∀ p ∈ B,p.Prime) (disjoint : Disjoint T B) (enough : (∏ p ∈ B, (p - 1)) ≤ k)
    (factor : m*(m+1)=(∏ p ∈ T,p)*q) (large : m < (k/(∏ p ∈ B, (p - 1)))*q) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  by_contra first
  exact (Nat.not_lt_of_ge (totient_cofactor_bound hm hk T B size primeT primeB
    disjoint enough factor first)) large

#print axioms totient_support_witness
#print axioms totient_record_product
#print axioms totient_cofactor_bound
#print axioms totient_earlier_of_large_cofactor
end WilsonCRT

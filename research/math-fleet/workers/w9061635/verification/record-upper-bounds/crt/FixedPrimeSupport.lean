import OrderedSteps

namespace WilsonCRT
open Finset

/-- An ordered short-pair theorem for the fixed primes B combines with the
ordinary CRT cuts on any disjoint support T. Every prime in T and B is then
present in the smaller consecutive product, including fixed primes absent
from the original alleged record. -/
theorem fixed_prime_witness {k b : ℕ} (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B)
    (pairs : ∀ x : ℕ → ℕ, (∀ i ≤ k,x i ≤ (∏ p ∈ T,p)-1) →
      ∃ i j : ℕ, i < j ∧ j ≤ k ∧
        (∀ p ∈ B,x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p]) ∧
        b*(x j-x i) ≤ (∏ p ∈ T,p)-1 ∧ b*(x i-x j) ≤ (∏ p ∈ T,p)-1) :
    ∃ r : ℕ, 1 ≤ r ∧ b*r ≤ (∏ p ∈ T,p)-1 ∧
      (T∪B).card=k+B.card ∧ (∀ p ∈ T∪B,p.Prime) ∧
        (∏ p ∈ T∪B,p) ∣ r*(r+1) := by
  classical
  obtain ⟨x,bounds,steps⟩ := ordered_root_family hk T size primeT
  obtain ⟨i,j,lt,hj,fixed,forward,backward⟩ := pairs x
    (fun i hi => Nat.le_pred_of_lt (bounds i hi))
  obtain ⟨ne,sep,cut⟩ := steps i j lt hj
  have allprime (p : ℕ) (hp : p ∈ T∪B) : p.Prime :=
    (mem_union.mp hp).elim (primeT p) (primeB p)
  have good (p : ℕ) (hp : p ∈ T∪B) : x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p] :=
    (mem_union.mp hp).elim (cut p) (fixed p)
  obtain ⟨r,pos,le,div⟩ := witness_of_good_step (T∪B) allprime ne sep good
  have bound : b*(max (x j-x i) (x i-x j)) ≤ (∏ p ∈ T,p)-1 := by
    rcases le_total (x j-x i) (x i-x j) with h | h
    · simpa only [max_eq_right h] using backward
    · simpa only [max_eq_left h] using forward
  exact ⟨r,pos,(Nat.mul_le_mul_left b le).trans bound,
    by rw [Finset.card_union_of_disjoint disjoint,size],allprime,div⟩

/-- The complementary quotient includes all prime powers which were not used
in the cut support. The set of fixed primes does not have to divide the
original consecutive product. -/
theorem cofactor_bound_of_short_witness {k b m q : ℕ} (hm : 1 ≤ m) (T B : Finset ℕ)
    (primeT : ∀ p ∈ T,p.Prime)
    (factor : m*(m+1)=(∏ p ∈ T,p)*q)
    (witness : ∃ r : ℕ, 1 ≤ r ∧ b*r ≤ (∏ p ∈ T,p)-1 ∧
      (T∪B).card=k+B.card ∧ (∀ p ∈ T∪B,p.Prime) ∧ (∏ p ∈ T∪B,p) ∣ r*(r+1))
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) : b*q ≤ m := by
  obtain ⟨r,pos,bound,size,prime,div⟩ := witness
  have min : m ≤ r := by
    by_contra! earlier
    exact first ⟨r,pos,earlier,T∪B,size,prime,div⟩
  have lower : b*m < ∏ p ∈ T,p := by
    have le := Nat.mul_le_mul_left b min
    have positive := Finset.prod_pos (fun p hp => (primeT p hp).pos)
    omega
  have hq : 0 < q := by
    by_contra! h
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at factor
    have positive : 0 < m*(m+1) := by positivity
    omega
  have strict : m*(b*q) < m*(m+1) := by
    calc
      m*(b*q) = (b*m)*q := by ring
      _ < (∏ p ∈ T,p)*q := Nat.mul_lt_mul_of_pos_right lower hq
      _ = m*(m+1) := factor.symm
  by_contra! h
  have impossible := Nat.mul_le_mul_left m (show m+1 ≤ b*q by omega)
  omega

#print axioms fixed_prime_witness
#print axioms cofactor_bound_of_short_witness
end WilsonCRT

import ShortPrimeProduct
import Mathlib.Algebra.Ring.Parity

namespace WilsonCRT
open Finset

/-- Parity supplies the prime 2 at every positive consecutive-product witness,
so only the odd primes require CRT coordinates. -/
theorem odd_support_witness {k : ℕ} (hk : 2 ≤ k) (T : Finset ℕ)
    (card : T.card=k) (prime : ∀ p ∈ T, p.Prime) (odd : 2 ∉ T) :
    ∃ r : ℕ, 1 ≤ r ∧ k*r ≤ (∏ p ∈ T,p)-1 ∧
      (insert 2 T).card=k+1 ∧ (∀ p ∈ insert 2 T, p.Prime) ∧
      (∏ p ∈ insert 2 T,p) ∣ r*(r+1) := by
  classical
  obtain ⟨r,hr,bound,divides⟩ := short_prime_product_witness hk T card prime
  have extended (p : ℕ) (hp : p ∈ insert 2 T) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact prime p hp
  refine ⟨r,hr,bound,by rw [Finset.card_insert_of_notMem odd,card],extended,?_⟩
  apply Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (extended p hp))
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact Nat.two_dvd_mul_add_one r
  · exact (Finset.dvd_prod_of_mem id hp).trans divides

/-- If an odd support has product at most k*m, it gives a strictly earlier
(k+1)-prime witness, with the even prime restored for free. -/
theorem odd_support_descent {k m : ℕ} (hk : 2 ≤ k) (T : Finset ℕ)
    (card : T.card=k) (prime : ∀ p ∈ T,p.Prime) (odd : 2 ∉ T)
    (small : (∏ p ∈ T,p) ≤ k*m) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+1 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  obtain ⟨r,hr,bound,size,pr,divides⟩ := odd_support_witness hk T card prime odd
  have pos : 0 < ∏ p ∈ T,p := Finset.prod_pos fun p hp => (prime p hp).pos
  have early : r < m := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left k h
    omega
  exact ⟨r,hr,early,insert 2 T,size,pr,divides⟩

/-- If a record admits no earlier (k+1)-prime witness, the omitted factors
and excess powers in its complementary cofactor obey 2*k*q ≤ m. -/
theorem restricted_cofactor {k m q : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (T : Finset ℕ)
    (card : T.card=k) (prime : ∀ p ∈ T,p.Prime) (odd : 2 ∉ T)
    (factor : m*(m+1)=2*(∏ p ∈ T,p)*q)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+1 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) : 2*k*q ≤ m := by
  have lower : k*m < ∏ p ∈ T,p := by
    by_contra! h
    exact first (odd_support_descent hk T card prime odd h)
  have hq : 0 < q := by
    by_contra! h
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at factor
    have pos : 0 < m*(m+1) := by positivity
    omega
  have strict : m*(2*k*q) < m*(m+1) := by
    calc
      m*(2*k*q) = (k*m)*(2*q) := by ring
      _ < (∏ p ∈ T,p)*(2*q) := Nat.mul_lt_mul_of_pos_right lower (by omega)
      _ = 2*(∏ p ∈ T,p)*q := by ring
      _ = m*(m+1) := factor.symm
  by_contra! h
  have impossible := Nat.mul_le_mul_left m (show m+1 ≤ 2*k*q by omega)
  omega

#print axioms odd_support_witness
#print axioms odd_support_descent
#print axioms restricted_cofactor
end WilsonCRT

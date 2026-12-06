import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace Erdos132.PrimePowerHeight

open Finset
open scoped BigOperators

/-- Choose the largest power of p² strictly below the number of sites. -/
def exponent (p n : ℕ) : ℕ := Nat.log (p^2) (n-1)
def weight (p n : ℕ) : ℕ := (p^2)^exponent p n

theorem bounds {n p : ℕ} (two : 2≤n) (prime : p.Prime) :
    weight p n<n ∧ n≤p^2*weight p n := by
  have small := Nat.pow_log_le_self (p^2) (show n-1≠0 by omega)
  have base : 1<p^2 := by nlinarith only [prime.two_le]
  have big := Nat.lt_pow_succ_log_self base (n-1)
  rw [pow_succ,Nat.mul_comm] at big
  change (p^2)^Nat.log (p^2) (n-1)<n ∧ n≤p^2*(p^2)^Nat.log (p^2) (n-1)
  omega

theorem weight_as_square (p n : ℕ) : (p^exponent p n)^2=weight p n := by
  simp only [weight,←pow_mul,Nat.mul_comm (exponent p n) 2]

theorem order_product (P : Finset ℕ) (n : ℕ) (two : 2≤n)
    (primes : ∀ p∈P, p.Prime) :
    n^P.card ≤ (∏ p∈P,p^2)*(∏ p∈P,weight p n) := by
  calc
    _ = ∏ _p∈P,n := by simp
    _ ≤ ∏ p∈P,(p^2*weight p n) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (bounds two (primes p hp)).2)
    _ = _ := prod_mul_distrib

/-- Distinct primes can be assigned to the same rare length. Coprimality
permits the product of all their powers to divide the product of the labels. -/
theorem witness_product {α : Type*} (S : Finset α) (label : α → ℤ)
    (positive : ∀ a∈S,0<label a) (P : Finset ℕ) (n H : ℕ)
    (primes : ∀ p∈P,p.Prime) (height : ∀ a∈S,label a≤(H:ℤ))
    (witness : ∀ p∈P,∃ a∈S, (weight p n:ℤ) ∣ label a) :
    (∏ p∈P,weight p n) ≤ H^S.card := by
  classical
  have expression (p : ℕ) : (weight p n : ℤ)=(p:ℤ)^(2*exponent p n) := by
    simp only [weight,Nat.cast_pow,pow_mul]
  have dvd : (∏ p∈P,(weight p n:ℤ)) ∣ ∏ a∈S,label a := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq different
      change IsCoprime (weight p n:ℤ) (weight q n:ℤ)
      rw [expression p,expression q]
      exact ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr different).isCoprime.pow_left.pow_right
    · intro p hp
      obtain ⟨a,ha,h⟩ := witness p hp
      exact h.trans (dvd_prod_of_mem label ha)
  have castBound : (∏ p∈P,(weight p n:ℤ))≤(H:ℤ)^S.card := calc
    _ ≤ ∏ a∈S,label a := Int.le_of_dvd (Finset.prod_pos positive) dvd
    _ ≤ ∏ _a∈S,(H:ℤ) := Finset.prod_le_prod (fun a ha => (positive a ha).le) height
    _ = _ := by simp
  exact_mod_cast castBound

/-- At polynomial height n^D, every set of distinct eligible primes whose
squared product is below n contributes its full cardinality divided by D. -/
theorem count (P : Finset ℕ) (n D R : ℕ) (two : 2≤n) (primes : ∀ p∈P,p.Prime)
    (budget : (∏ p∈P,weight p n) ≤ (n^D)^R)
    (large : (∏ p∈P,p^2)<n) : P.card≤D*R := by
  have bound := (order_product P n two primes).trans
    (Nat.mul_le_mul_left (∏ p∈P,p^2) budget)
  rw [←pow_mul] at bound
  by_contra! high
  have powBound := Nat.pow_le_pow_right (by omega : 0<n) (show D*R+1≤P.card by omega)
  rw [pow_succ] at powBound
  have lo := powBound.trans bound
  rw [Nat.mul_comm (∏ p∈P,p^2) (n^(D*R))] at lo
  exact (not_lt_of_ge lo) (Nat.mul_lt_mul_of_pos_left large (pow_pos (by omega) _))

/-- No asymptotic prime-distribution bound is needed. The prime list is
chosen once for a requested lower bound and its powers grow with n. -/
theorem inert_list (k : ℕ) : ∃ P : Finset ℕ, P.card=k ∧ ∀ p∈P,p.Prime ∧ p%3=2 := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨P,size,ok⟩ := ih
    obtain ⟨p,above,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq (P.sup id)
      (q:=3) (a:=2) (by decide) (by decide)
    have fresh : p∉P := by
      intro hp
      exact (not_lt_of_ge (Finset.le_sup (f:=id) hp)) above
    refine ⟨insert p P,by simp [fresh,size],?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | inP
    · exact ⟨prime,res⟩
    · exact ok q inP

end Erdos132.PrimePowerHeight
#print axioms Erdos132.PrimePowerHeight.bounds
#print axioms Erdos132.PrimePowerHeight.order_product
#print axioms Erdos132.PrimePowerHeight.witness_product
#print axioms Erdos132.PrimePowerHeight.count
#print axioms Erdos132.PrimePowerHeight.inert_list

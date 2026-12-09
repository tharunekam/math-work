import OrderedSteps
import ThreeSpacing
import Mathlib.Algebra.Ring.Parity

namespace WilsonCRT
open Finset

/-- For k primes outside {2,3}, the forward-three spacing step gives a
positive (k+2)-prime witness with floor(k/2)*r at most their product minus one. -/
theorem two_three_support_witness {k : ℕ} (hk : 2 ≤ k) (T : Finset ℕ)
    (size : T.card=k) (pr : ∀ p ∈ T,p.Prime) (two : 2 ∉ T) (three : 3 ∉ T) :
    ∃ r : ℕ, 1 ≤ r ∧ (k/2)*r ≤ (∏ p ∈ T,p)-1 ∧
      (insert 2 (insert 3 T)).card=k+2 ∧ (∀ p ∈ insert 2 (insert 3 T),p.Prime) ∧
      (∏ p ∈ insert 2 (insert 3 T),p) ∣ r*(r+1) := by
  classical
  let D := ∏ p ∈ T,p
  obtain ⟨x,bounds,steps⟩ := ordered_root_family hk T size pr
  have inside (i : ℕ) (hi : i ≤ k) : x i ≤ D-1 := by
    have h := bounds i hi
    change x i < D at h
    omega
  obtain ⟨i,j,lt,hj,mod3,forward,backward⟩ := short_good_pair_three hk x inside
  obtain ⟨ne,sep,good⟩ := steps i j lt hj
  have pr3 (p : ℕ) (hp : p ∈ insert 3 T) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_three
    · exact pr p hp
  have unionGood (p : ℕ) (hp : p ∈ insert 3 T) : x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p] := by
    rcases mem_insert.mp hp with rfl | hp
    · exact mod3
    · exact good p hp
  obtain ⟨r,positive,le,div⟩ := witness_of_good_step (insert 3 T) pr3 ne sep unionGood
  have maxBound : (k/2)*(max (x j-x i) (x i-x j)) ≤ D-1 := by
    rcases le_total (x j-x i) (x i-x j) with h | h
    · simpa only [max_eq_right h] using backward
    · simpa only [max_eq_left h] using forward
  have not2 : (2:ℕ) ∉ insert 3 T := by simp [two]
  have card : (insert 2 (insert 3 T)).card=k+2 := by
    rw [Finset.card_insert_of_notMem not2,Finset.card_insert_of_notMem three,size]
  have extended (p : ℕ) (hp : p ∈ insert 2 (insert 3 T)) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact pr3 p hp
  refine ⟨r,positive,(Nat.mul_le_mul_left (k/2) le).trans maxBound,card,extended,?_⟩
  apply Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (extended p hp))
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact Nat.two_dvd_mul_add_one r
  · exact (Finset.dvd_prod_of_mem id hp).trans div

theorem two_three_support_descent {k m : ℕ} (hk : 2 ≤ k) (T : Finset ℕ)
    (size : T.card=k) (pr : ∀ p ∈ T,p.Prime) (two : 2 ∉ T) (three : 3 ∉ T)
    (small : (∏ p ∈ T,p) ≤ (k/2)*m) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  obtain ⟨r,pos,bound,card,prime,divides⟩ := two_three_support_witness hk T size pr two three
  have positive := Finset.prod_pos (fun p hp => (pr p hp).pos)
  have early : r < m := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (k/2) h
    omega
  exact ⟨r,pos,early,insert 2 (insert 3 T),card,prime,divides⟩

theorem two_three_cofactor {k m q : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (T : Finset ℕ)
    (size : T.card=k) (pr : ∀ p ∈ T,p.Prime) (two : 2 ∉ T) (three : 3 ∉ T)
    (factor : m*(m+1)=6*(∏ p ∈ T,p)*q)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) :
    6*(k/2)*q ≤ m := by
  have lower : (k/2)*m < ∏ p ∈ T,p := by
    by_contra! h
    exact first (two_three_support_descent hk T size pr two three h)
  have hq : 0 < q := by
    by_contra! h
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at factor
    have positive : 0 < m*(m+1) := by positivity
    omega
  have strict : m*(6*(k/2)*q) < m*(m+1) := by
    calc
      m*(6*(k/2)*q) = ((k/2)*m)*(6*q) := by ring
      _ < (∏ p ∈ T,p)*(6*q) := Nat.mul_lt_mul_of_pos_right lower (by omega)
      _ = 6*(∏ p ∈ T,p)*q := by ring
      _ = m*(m+1) := factor.symm
  by_contra! h
  have impossible := Nat.mul_le_mul_left m (show m+1 ≤ 6*(k/2)*q by omega)
  omega

#print axioms two_three_support_witness
#print axioms two_three_support_descent
#print axioms two_three_cofactor
end WilsonCRT

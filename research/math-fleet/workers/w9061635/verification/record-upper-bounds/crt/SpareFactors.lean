import Mathlib

namespace WilsonSpare
open Finset

/-- At least one of the two even neighbors of a sufficiently large odd
integer is twice an odd integer greater than one. It supplies two primes
outside the original odd product. -/
theorem spare_odd_neighbor {D : ℕ} (large : 7 ≤ D) (odd : D%2=1) :
    ∃ r p : ℕ, 1 ≤ r ∧ r ≤ D ∧ p.Prime ∧ p ≠ 2 ∧ ¬p ∣ D ∧
      p ∣ r*(r+1) ∧ D ∣ r*(r+1) := by
  let r := if D%4=1 then D else D-1
  let z := if D%4=1 then D+1 else D-1
  have hz6 : 6 ≤ z := by dsimp [z]; split <;> omega
  have mod4 : z%4=2 := by dsimp [z]; split <;> omega
  let p := (z/2).minFac
  have qprime : p.Prime := Nat.minFac_prime (by omega : z/2 ≠ 1)
  have half : p ∣ z/2 := Nat.minFac_dvd _
  have not2 : p ≠ 2 := by
    intro hp
    have ev : 2 ∣ z/2 := hp ▸ half
    omega
  have qz : p ∣ z := by
    rw [show z=(z/2)*2 by omega]
    exact dvd_mul_of_dvd_left half _
  have out : ¬p ∣ D := by
    intro div
    by_cases c : D%4=1
    · have plus : p ∣ D+1 := by simpa only [z,if_pos c] using qz
      have h := Nat.dvd_sub plus div
      rw [show D+1-D=1 by omega] at h
      exact qprime.not_dvd_one h
    · have minus : p ∣ D-1 := by simpa only [z,if_neg c] using qz
      have h := Nat.dvd_sub div minus
      rw [show D-(D-1)=1 by omega] at h
      exact qprime.not_dvd_one h
  have bounds : 1 ≤ r ∧ r ≤ D := by dsimp [r]; split <;> omega
  refine ⟨r,p,bounds.1,bounds.2,qprime,not2,out,?_,?_⟩
  · by_cases c : D%4=1
    · simpa only [r,if_pos c] using dvd_mul_of_dvd_right (by simpa only [z,if_pos c] using qz : p ∣ D+1) D
    · simpa only [r,if_neg c] using dvd_mul_of_dvd_left (by simpa only [z,if_neg c] using qz : p ∣ D-1) (D-1+1)
  · by_cases c : D%4=1
    · simpa only [r,if_pos c] using dvd_mul_right D (D+1)
    · rw [show r=D-1 by simp [r,c],show D-1+1=D by omega]
      exact dvd_mul_left D (D-1)

/-- Every k odd primes have a (k+2)-prime witness no larger than their
product. Neither the factor 2 nor the extra odd prime comes from this set. -/
theorem two_spare_witness {k : ℕ} (hk : 3 ≤ k) (T : Finset ℕ) (size : T.card=k)
    (prime : ∀ p ∈ T,p.Prime) (not2 : 2 ∉ T) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ ∏ p ∈ T,p ∧ ∃ S : Finset ℕ, S.card=k+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  classical
  let D := ∏ p ∈ T,p
  have grow : (2:ℕ)^T.card ≤ D := Finset.pow_card_le_prod T id 2 (fun p hp => (prime p hp).two_le)
  rw [size] at grow
  have eight : 8 ≤ D := ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans grow)
  have oddD : D%2=1 := by
    by_contra ne
    have div : 2 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨p,hp,dh⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp div
    have eq : 2=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (prime p hp)).mp dh
    exact not2 (eq.symm ▸ hp)
  obtain ⟨r,p,pos,bound,pr,ne,out,div,Ddiv⟩ := spare_odd_neighbor (by omega : 7 ≤ D) oddD
  have missing : p ∉ T := fun h => out (Finset.dvd_prod_of_mem id h)
  have second : (2:ℕ) ∉ insert p T := by simp [ne.symm,not2]
  have allprime (q : ℕ) (hq : q ∈ insert 2 (insert p T)) : q.Prime := by
    rcases mem_insert.mp hq with rfl | left
    · exact Nat.prime_two
    rcases mem_insert.mp left with rfl | member
    · exact pr
    · exact prime q member
  refine ⟨r,pos,bound,insert 2 (insert p T),?_,allprime,?_⟩
  · rw [Finset.card_insert_of_notMem second,Finset.card_insert_of_notMem missing,size]
  · apply Finset.prod_primes_dvd _ (fun q h => Nat.prime_iff.mp (allprime q h))
    intro q hq
    rcases mem_insert.mp hq with rfl | left
    · exact Nat.two_dvd_mul_add_one r
    rcases mem_insert.mp left with rfl | member
    · exact div
    · exact (Finset.dvd_prod_of_mem id member).trans Ddiv

#print axioms spare_odd_neighbor
#print axioms two_spare_witness
end WilsonSpare

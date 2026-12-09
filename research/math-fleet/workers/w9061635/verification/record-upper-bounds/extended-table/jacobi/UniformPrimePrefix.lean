import OMAReductions.R_oeis_a059958_R1_H2_R1
import FixedCover15015

namespace WilsonJacobi
open Finset OMA.S_oeis_a059958

/-- For every n ≥ 24, 30030(a(n)+1) is at most 2974 times the product of
the first n−1 primes. The multiplier/Jacobi argument applies to every
level, including those beyond any explicit numerical witness table. -/
theorem uniform_prime_prefix {n : ℕ} (hn : 24 ≤ n) :
    30030*(a n+1) ≤ 2974*(∏ p ∈ (range (n-1)).image (Nat.nth Nat.Prime),p) := by
  classical
  let A := (range (n-1)).image (Nat.nth Nat.Prime)
  let K : Finset ℕ := {2,3,5,7,11,13}
  let B : Finset ℕ := {3,5,7,11,13}
  let T := A\K
  let D := ∏ p ∈ T,p
  have allPrime (p : ℕ) (hp : p ∈ A) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have small : ∀ p ∈ (range 84).filter Nat.Prime, Nat.count Nat.Prime p < 23 := by decide +kernel
  have contains : (range 84).filter Nat.Prime ⊆ A := by
    intro p hp
    apply mem_image.mpr
    refine ⟨Nat.count Nat.Prime p,mem_range.mpr ?_,Nat.nth_count (mem_filter.mp hp).2⟩
    have := small p hp
    omega
  have inA : K ⊆ A := by
    intro p hp
    exact contains ((by decide +kernel : K ⊆ (range 84).filter Nat.Prime) hp)
  have cardA : A.card=n-1 := by
    change ((range (n-1)).image (Nat.nth Nat.Prime)).card=n-1
    rw [card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),card_range]
  have cardK : K.card=6 := by decide +kernel
  have cardT : T.card=n-1-6 := by
    change (A\K).card=_
    rw [card_sdiff_of_subset inA,cardA,cardK]
  have dis : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro p ht hb
    exact (mem_sdiff.mp ht).2 ((by decide +kernel : B ⊆ K) hb)
  have oddT : 2 ∉ T := fun h => (mem_sdiff.mp h).2 (by decide +kernel : 2 ∈ K)
  have primeT (p : ℕ) (hp : p ∈ T) : p.Prime := allPrime p (mem_sdiff.mp hp).1
  have pair : ({37,83}:Finset ℕ) ⊆ T := by
    intro p hp
    refine mem_sdiff.mpr ⟨contains ((by decide +kernel : ({37,83}:Finset ℕ) ⊆ (range 84).filter Nat.Prime) hp),?_⟩
    have separate : Disjoint ({37,83}:Finset ℕ) K := by decide +kernel
    exact fun hK => Finset.disjoint_left.mp separate hp hK
  have Qdiv : 3071 ∣ D := by
    have h := Finset.prod_dvd_prod_of_subset ({37,83}:Finset ℕ) T id pair
    have value : (∏p ∈ ({37,83}:Finset ℕ),p)=3071 := by decide +kernel
    exact value ▸ h
  have Dpos : 0 < D := Finset.prod_pos (fun p hp => (primeT p hp).pos)
  have Dlarge : 2 ≤ D := (by decide : 2 ≤ 3071).trans (Nat.le_of_dvd Dpos Qdiv)
  obtain ⟨r,pos,upper,S,sz,prime,div⟩ := witness_15015 T Dlarge rfl primeT dis oddT Qdiv
  have size : S.card=n := by omega
  have amin := Record23.least_le pos (Record23.count_ge_of_prod_dvd pos S prime size div)
  have le : a n+1 ≤ 2974*D := by omega
  have prodK : (∏p ∈ K,p)=30030 := by decide +kernel
  have reconstruct : D*(∏p ∈ K,p)=∏p ∈ A,p := Finset.prod_sdiff (f:=id) inA
  change 30030*(a n+1) ≤ 2974*(∏p ∈ A,p)
  calc
    _ ≤ 30030*(2974*D) := Nat.mul_le_mul_left _ le
    _=2974*(∏p ∈ A,p) := by rw [←reconstruct,prodK]; ring

#print axioms uniform_prime_prefix
end WilsonJacobi

import OMA.R_oeis_a059958_R1_H2_R1
import FixedCover255255

namespace WilsonJacobi
open Finset OMA.S_oeis_a059958

/-- The six-prime multiplier cover gives a uniform prime-prefix bound
from index 19 onward. -/
theorem uniform_prime_prefix_six {n : ℕ} (hn : 19≤n) :
    510510*(a n+1)≤44713*(∏p∈(range (n-1)).image (Nat.nth Nat.Prime),p) := by
  classical
  let A := (range (n-1)).image (Nat.nth Nat.Prime)
  let K : Finset ℕ := {2,3,5,7,11,13,17}
  let B : Finset ℕ := {3,5,7,11,13,17}
  let T := A\K
  let D := ∏p∈T,p
  have allPrime (p : ℕ) (hp : p∈A) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have small : ∀p∈(range 62).filter Nat.Prime,Nat.count Nat.Prime p<18 := by decide +kernel
  have contains : (range 62).filter Nat.Prime⊆A := by
    intro p hp
    apply mem_image.mpr
    refine ⟨Nat.count Nat.Prime p,mem_range.mpr ?_,Nat.nth_count (mem_filter.mp hp).2⟩
    have := small p hp
    omega
  have inA : K⊆A := by
    intro p hp
    exact contains ((by decide +kernel : K⊆(range 62).filter Nat.Prime) hp)
  have cardA : A.card=n-1 := by
    change ((range (n-1)).image (Nat.nth Nat.Prime)).card=n-1
    rw [card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),card_range]
  have cardK : K.card=7 := by decide +kernel
  have cardT : T.card=n-8 := by
    have difference := Finset.card_sdiff_of_subset inA
    change (A\K).card=n-8
    omega
  have dis : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro p ht hb
    exact (mem_sdiff.mp ht).2 ((by decide +kernel : B⊆K) hb)
  have oddT : 2∉T := fun h => (mem_sdiff.mp h).2 (by decide +kernel : 2∈K)
  have primeT (p : ℕ) (hp : p∈T) : p.Prime := allPrime p (mem_sdiff.mp hp).1
  have characterFactors : ({19,41,61}:Finset ℕ)⊆T := by
    intro p hp
    refine mem_sdiff.mpr ⟨contains ((by decide +kernel :
      ({19,41,61}:Finset ℕ)⊆(range 62).filter Nat.Prime) hp),?_⟩
    have separate : Disjoint ({19,41,61}:Finset ℕ) K := by decide +kernel
    exact fun hK => Finset.disjoint_left.mp separate hp hK
  have Qdiv : 47519∣D := by
    have h := Finset.prod_dvd_prod_of_subset ({19,41,61}:Finset ℕ) T id characterFactors
    have value : (∏p∈({19,41,61}:Finset ℕ),p)=47519 := by decide +kernel
    exact value ▸ h
  have Dpos : 0<D := Finset.prod_pos (fun p hp => (primeT p hp).pos)
  have Dlarge : 2≤D := (by decide : 2≤47519).trans (Nat.le_of_dvd Dpos Qdiv)
  obtain ⟨r,pos,upper,S,size,prime,div⟩ := witness_255255 T Dlarge rfl primeT dis oddT Qdiv
  have sizeN : S.card=n := by omega
  have minimum := Record23.least_le pos (Record23.count_ge_of_prod_dvd pos S prime sizeN div)
  have cap : a n+1≤44713*D := by omega
  have prodK : (∏p∈K,p)=510510 := by decide +kernel
  have reconstruct : D*(∏p∈K,p)=∏p∈A,p := Finset.prod_sdiff (f:=id) inA
  change 510510*(a n+1)≤44713*(∏p∈A,p)
  calc
    _≤510510*(44713*D) := Nat.mul_le_mul_left _ cap
    _=44713*(∏p∈A,p) := by rw [←reconstruct,prodK]; ring

#print axioms uniform_prime_prefix_six
end WilsonJacobi

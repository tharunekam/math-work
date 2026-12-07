import Mathlib

namespace Erdos132.TorsionEnergy

open scoped Classical BigOperators

/-- The exact second moment of the distance-label multiplicities is the
sum of the ordered coincidence counts over all observer pairs. -/
theorem expand {ι α : Type*} (G : Finset ι) (T : Finset α) (w : ι→α→ℕ) :
    (∑t∈T,(∑i∈G,w i t)^2)=∑i∈G,∑k∈G,∑t∈T,w i t*w k t := by
  classical
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Nat.mul_comm]

theorem representatives {ι α : Type*} [DecidableEq ι] (G : Finset ι) (T : Finset α)
    (w : ι→α→ℕ) (j C : ℕ) (occupied : 0<G.card)
    (row : ∀i∈G,(∑t∈T,w i t)=j)
    (diagonal : ∀i∈G,(∑t∈T,w i t*w i t)≤2*j)
    (different : ∀i∈G,∀k∈G,i≠k → (∑t∈T,w i t*w k t)≤C) :
    j^2*G.card≤T.card*(2*j+C*(G.card-1)) := by
  classical
  let W t := ∑i∈G,w i t
  have total : (∑t∈T,W t)=G.card*j := by
    change (∑t∈T,∑i∈G,w i t)=_
    rw [Finset.sum_comm]
    calc
      _ = ∑_i∈G,j := Finset.sum_congr rfl (fun i hi => row i hi)
      _ = _ := by simp
  have one (i : ι) (hi : i∈G) : (∑k∈G,∑t∈T,w i t*w k t)≤2*j+C*(G.card-1) := by
    have sum := Finset.sum_le_sum (s:=G.erase i) (f:=fun k => ∑t∈T,w i t*w k t)
      (g:=fun _ => C) (fun k hk => different i hi k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1.symm)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hi] at sum
    have atI := diagonal i hi
    have split := Finset.sum_erase_add G (fun k => ∑t∈T,w i t*w k t) hi
    calc
      _ = (∑ k ∈ G.erase i, ∑ t ∈ T, w i t*w k t) + ∑ t ∈ T, w i t*w i t := split.symm
      _ ≤ (G.card-1)*C + 2*j := Nat.add_le_add sum atI
      _ = _ := by ac_rfl
  have upper := Finset.sum_le_sum (s:=G) one
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have moment : (∑t∈T,W t^2)≤G.card*(2*j+C*(G.card-1)) := by
    change (∑t∈T,(∑i∈G,w i t)^2)≤_
    rw [expand]
    exact upper
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) W
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,Nat.mul_one,total] at cs
  have product := Nat.mul_le_mul_left T.card moment
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_right bad occupied
  nlinarith

#print axioms expand
#print axioms representatives

end Erdos132.TorsionEnergy

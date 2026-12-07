import Mathlib

namespace FleetHelpers.PairDeficitMatrix
open Finset
open scoped BigOperators

theorem doubleRowLE {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ι → ℤ)
    (symm : ∀ i j,t i j=t j i) (nonneg : ∀ i j,0≤t i j) (loop : ∀ i,t i i=0) (i : ι) :
    2*(∑ j,t i j)≤∑ a,∑ b,t a b := by
  have single (j : ι) : t i j≤∑ b,t j b := by
    rw [symm i j]
    exact single_le_sum (fun a _ => nonneg j a) (mem_univ i)
  have other : ∑ j ∈ univ.erase i,t i j ≤ ∑ j ∈ univ.erase i,∑ b,t j b :=
    sum_le_sum (fun j _ => single j)
  have r := sum_erase_add (univ : Finset ι) (fun j => t i j) (mem_univ i)
  have full := sum_erase_add (univ : Finset ι) (fun j => ∑ b,t j b) (mem_univ i)
  rw [loop] at r
  omega

theorem degreeBounds (d : Fin 13 → ℤ) (q : Fin 13 → Fin 13 → ℤ)
    (diag : ∀ i,q i i=0) (symm : ∀ i j,q i j=q j i)
    (mass : ∑ i,d i=483)
    (pairs : ∀ i,∑ j,q i j=2*d i) (cap : ∀ i j,i≠j → q i j≤d i+d j-68) :
    ∀ i,d i≤38 := by
  let t := fun i j => if i=j then 0 else d i+d j-68-q i j
  have t_non (i j : Fin 13) : 0≤t i j := by
    by_cases e : i=j
    · simp [t,e]
    · have h := cap i j e
      simp [t,e]; omega
  have t_sym (i j : Fin 13) : t i j=t j i := by
    by_cases e : i=j
    · subst j; rfl
    · change (if i=j then 0 else _)=(if j=i then 0 else _)
      rw [if_neg e,if_neg (Ne.symm e),symm j i,add_comm (d j) (d i)]
  have t_loop (i : Fin 13) : t i i=0 := by simp [t]
  have row (i : Fin 13) : ∑ j,t i j=9*(d i-37) := by
    have split := sum_erase_add (univ : Finset (Fin 13)) (fun j => t i j) (mem_univ i)
    have base := sum_erase_add (univ : Finset (Fin 13)) (fun j => d i+d j-68-q i j) (mem_univ i)
    have rest : ∑ j ∈ univ.erase i,t i j=∑ j ∈ univ.erase i,(d i+d j-68-q i j) := by
      apply sum_congr rfl
      intro j h
      exact if_neg (Ne.symm (mem_erase.mp h).1)
    have all : ∑ j,(d i+d j-68-q i j)=13*d i+483-13*68-2*d i := by
      simp [sum_sub_distrib,sum_add_distrib,mass,pairs,nsmul_eq_mul]
    rw [rest,t_loop] at split
    rw [diag,all] at base
    omega
  have total : ∑ a,∑ b,t a b=18 := by
    simp_rw [row]
    rw [←mul_sum,sum_sub_distrib,mass]
    norm_num
  intro i
  have h := doubleRowLE t t_sym t_non t_loop i
  rw [row,total] at h
  omega

#print axioms doubleRowLE
#print axioms degreeBounds
end FleetHelpers.PairDeficitMatrix

import MannFourSlots
import Mathlib.Tactic

open Finset
open scoped BigOperators Classical

namespace Erdos132.MannFourSlots
variable {K : Type*} [Field K] [CharZero K]

/-- The missing coefficient gives the oriented sign r-t=-1. This works
with arbitrary characteristic-zero torsion; no auxiliary extension field,
conjugate-basis degree or decomposition of eta has been assumed. -/
theorem three_terms {n e : ℕ} (hn : 0<n) (en : Even n) {z : K} (hz : IsPrimitiveRoot z n)
    (r t A eta : K) (rn : r^n=1) (tn : t^n=1) (an : A^n=1) (et : eta^n=1)
    (de : 210∣e) (ee : Even e) (re : r^e=1) (te : t^e=1)
    (four : IsPrimitiveRoot (A^e) 4)
    (equation : r-t+A-A^2=eta/r-eta/t+eta/A-eta/A^2) : r=t ∨ r-t=-1 := by
  let u : Fin 4→K := ![r,-t,A,-A^2]
  let tag : Fin 4→Fin 4 := ![0,0,1,2]
  have a0 : A≠0 := by intro h; simpa [h,hn.ne'] using an
  have swap (k l : ℕ) : (A^k)^l=(A^l)^k := by rw [←pow_mul,Nat.mul_comm k l,pow_mul]
  have roots (i : Fin 4) : u i^n=1 := by
    fin_cases i <;> simp [u,en.neg_pow,rn,tn,an,swap 2 n]
  have tags (i : Fin 4) : u i^e=(A^e)^(tag i).val := by
    fin_cases i <;> simp [u,tag,ee.neg_pow,re,te,swap 2 e]
  have sums : (∑ i,u i)=∑ i,eta/u i := by
    simpa (config := {decide := true}) [Fin.sum_univ_succ,u,sub_eq_add_neg,add_assoc] using equation
  have non : (∑ i,if tag i=(1:Fin 4) then u i else 0)≠0 := by
    simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using a0
  obtain ⟨j,_,slots⟩ := reflected hn hz u roots eta et sums (by decide) de four tag tags 1 non
  fin_cases j
  · have impossible : A=0 := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 1
    exact False.elim (a0 impossible)
  · have impossible : -(A^2)=0 := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 2
    exact False.elim ((neg_ne_zero.mpr (pow_ne_zero 2 a0)) impossible)
  · right
    have one : A=eta/A := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 1
    have zero : r-t=-(eta/A^2) := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u,sub_eq_add_neg] using slots 0
    have ac := (eq_div_iff a0).mp one
    have η : eta=A^2 := by linear_combination -ac
    simpa [η,a0] using zero
  · left
    have zero : r-t=0 := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u,sub_eq_add_neg] using slots 0
    exact sub_eq_zero.mp zero

/-- Four occupied slots leave only the three exact coefficient alternatives
for a pure reciprocal cubic. -/
theorem four_terms {n e : ℕ} (hn : 0<n) (en : Even n) {z : K} (hz : IsPrimitiveRoot z n)
    (s A eta : K) (sn : s^n=1) (an : A^n=1) (et : eta^n=1)
    (de : 210∣e) (ee : Even e) (se : s^e=1) (four : IsPrimitiveRoot (A^e) 4)
    (equation : -s+A-A^2+A^3= -(eta/s)+eta/A-eta/A^2+eta/A^3) :
    A^4=s^2 ∨ A^4=s ∨ s=1 := by
  let u : Fin 4→K := ![-s,A,-A^2,A^3]
  let tag : Fin 4→Fin 4 := id
  have a0 : A≠0 := by intro h; simpa [h,hn.ne'] using an
  have s0 : s≠0 := by intro h; simpa [h,hn.ne'] using sn
  have a2 : A^2≠0 := pow_ne_zero 2 a0
  have a3 : A^3≠0 := pow_ne_zero 3 a0
  have swap (k l : ℕ) : (A^k)^l=(A^l)^k := by rw [←pow_mul,Nat.mul_comm k l,pow_mul]
  have roots (i : Fin 4) : u i^n=1 := by
    fin_cases i <;> simp [u,en.neg_pow,sn,an,swap 2 n,swap 3 n]
  have tags (i : Fin 4) : u i^e=(A^e)^(tag i).val := by
    fin_cases i <;> simp [u,tag,ee.neg_pow,se,swap 2 e,swap 3 e]
  have sums : (∑ i,u i)=∑ i,eta/u i := by
    simpa (config := {decide := true}) [Fin.sum_univ_succ,u,sub_eq_add_neg,add_assoc] using equation
  have non : (∑ i,if tag i=(1:Fin 4) then u i else 0)≠0 := by
    simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using a0
  obtain ⟨j,_,slots⟩ := reflected hn hz u roots eta et sums (by decide) de four tag tags 1 non
  fin_cases j
  · left
    have h : -s= -(eta/s) := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 0
    have k : A=eta/A^3 := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 1
    have hs := (eq_div_iff s0).mp (neg_inj.mp h)
    have ha := (eq_div_iff a3).mp k
    linear_combination ha-hs
  · right; left
    have h : -s=eta/A := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 0
    have k : -(A^2)=eta/A^3 := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 2
    have hs := (eq_div_iff a0).mp h
    have ha := (eq_div_iff a3).mp k
    apply mul_right_cancel₀ a0
    linear_combination hs-ha
  · right; right
    have h : -s= -(eta/A^2) := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 0
    have k : A=eta/A := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 1
    have hs := (eq_div_iff a2).mp (neg_inj.mp h)
    have ha := (eq_div_iff a0).mp k
    apply mul_right_cancel₀ a2
    linear_combination hs-ha
  · right; right
    have h : -s=eta/A^3 := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 0
    have k : A= -(eta/A^2) := by simpa (config := {decide := true}) [Fin.sum_univ_succ,tag,u] using slots 1
    have hs := (eq_div_iff a3).mp h
    have hneg : -A=eta/A^2 := by linear_combination -k
    have ha := (eq_div_iff a2).mp hneg
    apply mul_right_cancel₀ a3
    linear_combination ha-hs

end Erdos132.MannFourSlots

#print axioms Erdos132.MannFourSlots.three_terms
#print axioms Erdos132.MannFourSlots.four_terms

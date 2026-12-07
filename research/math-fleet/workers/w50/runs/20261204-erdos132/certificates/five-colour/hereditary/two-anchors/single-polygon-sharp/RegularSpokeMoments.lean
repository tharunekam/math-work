import Mathlib

namespace Erdos132.RegularSpokeMoments
open Finset
open scoped BigOperators ComplexConjugate

/-- First and second squared-chord moments for inverse-paired complex
coordinates with their first two Fourier coefficients zero. -/
theorem moments {ι : Type*} (S : Finset ι) (r s : ι→ℂ)
    (unit : ∀i∈S,r i*s i=1)
    (r₁ : ∑i∈S,r i=0) (s₁ : ∑i∈S,s i=0)
    (r₂ : ∑i∈S,(r i)^2=0) (s₂ : ∑i∈S,(s i)^2=0)
    (p q : ℂ) :
    (∑i∈S,(p-r i)*(q-s i))=(S.card:ℂ)*(1+p*q) ∧
    (∑i∈S,((p-r i)*(q-s i))^2)=(S.card:ℂ)*((1+p*q)^2+2*p*q) := by
  let c : ℂ:=1+p*q
  have val (i : ι) (h : i∈S) : (p-r i)*(q-s i)=c-p*s i-q*r i := by
    dsimp [c]
    linear_combination unit i h
  have sq (i : ι) (h : i∈S) :
      ((p-r i)*(q-s i))^2=c^2+2*p*q+p^2*(s i)^2+q^2*(r i)^2-
        (2*c*p)*s i-(2*c*q)*r i := by
    rw [val i h]
    linear_combination (2*p*q)*(unit i h)
  constructor
  · rw [sum_congr rfl val]
    simp [sum_sub_distrib,←mul_sum,r₁,s₁,nsmul_eq_mul,c]
  · rw [sum_congr rfl sq]
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,r₁,s₁,r₂,s₂,mul_zero,
      sub_zero,add_zero,sum_const,nsmul_eq_mul]
    dsimp [c]
    ring

private theorem conj_unit {z : ℂ} (unit : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',unit]
  norm_num

private theorem complex_square (x z : ℂ) :
    (dist x z:ℂ)^2=(x-z)*(conj x-conj z) := by
  rw [←map_sub,Complex.dist_eq,Complex.mul_conj']
  norm_cast

theorem regular {m : ℕ} (hm : 3≤m) (z : ℂ) (prim : IsPrimitiveRoot z m) (x : ℂ) :
    (∑j∈range m,(dist x (z^j):ℂ)^2)=(m:ℂ)*(1+x*conj x) ∧
    (∑j∈range m,(dist x (z^j):ℂ)^4)=(m:ℂ)*((1+x*conj x)^2+2*x*conj x) := by
  let r : ℕ→ℂ:=fun j=>z^j
  let s : ℕ→ℂ:=fun j=>conj (z^j)
  have r₁ : ∑j∈range m,r j=0 := prim.geom_sum_eq_zero (by omega)
  have z2 : z^2≠1 := prim.pow_ne_one_of_pos_of_lt (by decide) (by omega)
  have r₂ : ∑j∈range m,(r j)^2=0 := by
    have zero : ∑j∈range m,(z^2)^j=0 := by
      refine eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne z2.symm) ?_
      rw [mul_neg_geom_sum]
      have p : (z^2)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,prim.pow_eq_one,one_pow]
      rw [p,sub_self]
    simpa only [r,←pow_mul,Nat.mul_comm] using zero
  have s₁ : ∑j∈range m,s j=0 := by
    simpa only [s,r,map_sum,map_zero] using congrArg conj r₁
  have s₂ : ∑j∈range m,(s j)^2=0 := by
    simpa only [s,r,map_sum,map_pow,map_zero] using congrArg conj r₂
  have unit (j : ℕ) (_ : j∈range m) : r j*s j=1 := by
    apply conj_unit
    simp [r,norm_pow,prim.norm'_eq_one (by omega)]
  obtain ⟨a,b⟩:=moments (range m) r s unit r₁ s₁ r₂ s₂ x (conj x)
  have sq (j : ℕ) : (dist x (z^j):ℂ)^2=(x-r j)*(conj x-s j) := complex_square x (z^j)
  have fourth (j : ℕ) : (dist x (z^j):ℂ)^4=((x-r j)*(conj x-s j))^2 := by rw [←sq];ring
  constructor
  · simpa only [sq,card_range] using a
  · simpa only [fourth,card_range] using b

end Erdos132.RegularSpokeMoments
#print axioms Erdos132.RegularSpokeMoments.moments
#print axioms Erdos132.RegularSpokeMoments.regular

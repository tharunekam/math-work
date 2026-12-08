import Mathlib

namespace Erdos132.CircularAnchorAlgebra

section
variable {K : Type*} [Field K]

theorem equal_trace {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    x+x⁻¹=y+y⁻¹ ↔ x=y ∨ x*y=1 := by
  constructor
  · intro h
    have product : (x-y)*(x*y-1)=0 := by
      field_simp [hx,hy] at h
      linear_combination h
    rcases mul_eq_zero.mp product with hxy | hxy
    · exact Or.inl (sub_eq_zero.mp hxy)
    · exact Or.inr (sub_eq_zero.mp hxy)
  · rintro (rfl | h)
    · rfl
    · field_simp [hx,hy]
      linear_combination (x-y)*h

/-- The two conjugate coordinates of any three distinct host pins give a nonsingular system. -/
theorem host_determinant {a b c : K} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (ab : b≠a) (ac : c≠a) (bc : b≠c) :
    (b⁻¹-a⁻¹)*(c-a)-(b-a)*(c⁻¹-a⁻¹) ≠ 0 := by
  have identity :
      (b⁻¹-a⁻¹)*(c-a)-(b-a)*(c⁻¹-a⁻¹)=(b-a)*(c-a)*(b-c)/(a*b*c) := by
    field_simp [ha,hb,hc]
    <;> ring
  rw [identity]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab)
    (sub_ne_zero.mpr ac)) (sub_ne_zero.mpr bc)) (mul_ne_zero (mul_ne_zero ha hb) hc)

def spoke (x y a : K) : K := (x-a)*(y-a⁻¹)

theorem three_old_pins {a b c x y x' y' : K} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (ab : b≠a) (ac : c≠a) (bc : b≠c)
    (sameA : spoke x y a = spoke x' y' a)
    (sameB : spoke x y b = spoke x' y' b)
    (sameC : spoke x y c = spoke x' y' c) : x=x' ∧ y=y' := by
  have det := host_determinant ha hb hc ab ac bc
  unfold spoke at sameA sameB sameC
  have subtractB : (b⁻¹-a⁻¹)*(x-x')+(b-a)*(y-y')=0 := by
    linear_combination sameA-sameB
  have subtractC : (c⁻¹-a⁻¹)*(x-x')+(c-a)*(y-y')=0 := by
    linear_combination sameA-sameC
  have zeroX : ((b⁻¹-a⁻¹)*(c-a)-(b-a)*(c⁻¹-a⁻¹))*(x-x')=0 := by
    linear_combination (c-a)*subtractB-(b-a)*subtractC
  have zeroY : ((b⁻¹-a⁻¹)*(c-a)-(b-a)*(c⁻¹-a⁻¹))*(y-y')=0 := by
    linear_combination (b⁻¹-a⁻¹)*subtractC-(c⁻¹-a⁻¹)*subtractB
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp zeroX).resolve_left det),
    sub_eq_zero.mp ((mul_eq_zero.mp zeroY).resolve_left det)⟩

/-- Clearing the denominator obtained from two different old spokes on an axis. -/
theorem axial_equation {s t p q a b n d : K}
    (eqA : s*(1+t^2)-t*p=a) (eqB : s*(1+t^2)-t*q=b)
    (hn : n=b-a) (hd : d=p-q) :
    n=t*d ∧ s*(d^2+n^2)-n*d*p-d^2*a=0 := by
  have e : n=t*d := by
    rw [hn,hd]
    linear_combination eqA-eqB
  constructor
  · exact e
  · rw [e]
    linear_combination d^2*eqA
end

/-- Nontrivial, non-single-coset stabilizers for nine pins and at most eight chord values. -/
theorem nine_stabilizers {h k : ℕ} (hh : 1<h) (hk : 1<k)
    (cover : 9≤k*h) (difference : (2*k-1)*h≤17) :
    (h=3 ∧ k=3) ∨ (h=5 ∧ k=2) := by
  have boundH : h≤5 := by
    have lo : 3≤2*k-1 := by omega
    have step := Nat.mul_le_mul_right h lo
    omega
  interval_cases h <;> omega

#print axioms equal_trace
#print axioms host_determinant
#print axioms three_old_pins
#print axioms axial_equation
#print axioms nine_stabilizers
end Erdos132.CircularAnchorAlgebra

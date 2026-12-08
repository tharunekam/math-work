import TwoDoublingOrbits

namespace Erdos132.ThreeDoublingOrbits

def basis {F : Type*} [CommRing F] (x y : F) : Fin 16 → F :=
  ![x^0 * y^0,
    x^0 * y^1,
    x^0 * y^2,
    x^0 * y^3,
    x^1 * y^0,
    x^1 * y^1,
    x^1 * y^2,
    x^1 * y^3,
    x^2 * y^0,
    x^2 * y^1,
    x^2 * y^2,
    x^2 * y^3,
    x^3 * y^0,
    x^3 * y^1,
    x^3 * y^2,
    x^3 * y^3]

def coeff {F : Type*} [CommRing F] (s t a b c : F) : Fin 16 → F :=
  ![(-(a*b*c)) * 1 * (-s)^0 * (-t)^0 + (a*b+a*c+b*c) * 1 * (-s)^1 * (-t)^1 + (-(a+b+c)) * 1 * (-s)^2 * (-t)^2 + (1) * 1 * (-s)^3 * (-t)^3,
    (a*b+a*c+b*c) * 1 * (-s)^1 * (-t)^0 + (-(a+b+c)) * 2 * (-s)^2 * (-t)^1 + (1) * 3 * (-s)^3 * (-t)^2,
    (-(a+b+c)) * 1 * (-s)^2 * (-t)^0 + (1) * 3 * (-s)^3 * (-t)^1,
    (1) * 1 * (-s)^3 * (-t)^0,
    (a*b+a*c+b*c) * 1 * (-s)^0 * (-t)^1 + (-(a+b+c)) * 2 * (-s)^1 * (-t)^2 + (1) * 3 * (-s)^2 * (-t)^3,
    (a*b+a*c+b*c) * 1 * (-s)^0 * (-t)^0 + (-(a+b+c)) * 4 * (-s)^1 * (-t)^1 + (1) * 9 * (-s)^2 * (-t)^2,
    (-(a+b+c)) * 2 * (-s)^1 * (-t)^0 + (1) * 9 * (-s)^2 * (-t)^1,
    (1) * 3 * (-s)^2 * (-t)^0,
    (-(a+b+c)) * 1 * (-s)^0 * (-t)^2 + (1) * 3 * (-s)^1 * (-t)^3,
    (-(a+b+c)) * 2 * (-s)^0 * (-t)^1 + (1) * 9 * (-s)^1 * (-t)^2,
    (-(a+b+c)) * 1 * (-s)^0 * (-t)^0 + (1) * 9 * (-s)^1 * (-t)^1,
    (1) * 3 * (-s)^1 * (-t)^0,
    (1) * 1 * (-s)^0 * (-t)^3,
    (1) * 3 * (-s)^0 * (-t)^2,
    (1) * 3 * (-s)^0 * (-t)^1,
    (1) * 1 * (-s)^0 * (-t)^0]

/-- Explicit bidegree-(3,3) annihilator expansion, with no division. -/
theorem eval_identity {F : Type*} [CommRing F] (x y s t a b c : F) :
    (∑ j : Fin 16, coeff s t a b c j * basis x y j) =
      ((x-s)*(y-t)-a)*((x-s)*(y-t)-b)*((x-s)*(y-t)-c) := by
  simp [coeff, basis, Fin.sum_univ_succ] <;> ring

/-- Nonzero three-label palette for split binary norms implies n ≤ 16. -/
theorem split_three_bound {F : Type*} [Field F] (n : ℕ)
    (x y : Fin n → F) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∀ i k : Fin n, i ≠ k →
      (x k-x i)*(y k-y i)=a ∨
      (x k-x i)*(y k-y i)=b ∨
      (x k-x i)*(y k-y i)=c) : n ≤ 16 := by
  refine Erdos132.TwoDoublingOrbits.diagonal_evaluation_bound n 16
    (fun i => coeff (x i) (y i) a b c)
    (fun j k => basis (x k) (y k) j)
    ((-a)*(-b)*(-c)) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb))
      (neg_ne_zero.mpr hc)
  · intro i k
    rw [eval_identity]
    by_cases hik : i=k
    · subst k
      simp
    · rw [if_neg hik]
      rcases h i k hik with h' | h' | h' <;> rw [h'] <;> ring

/-- Cardinality consequence once the covering fibers are encoded injectively. -/
theorem cover_injection_bound {α : Type*} [Fintype α] (m b : ℕ)
    (f : α → Fin m × Fin b) (hf : Function.Injective f) :
    Fintype.card α ≤ m*b := by
  simpa using Fintype.card_le_of_injective f hf

end Erdos132.ThreeDoublingOrbits

#print axioms Erdos132.ThreeDoublingOrbits.eval_identity
#print axioms Erdos132.ThreeDoublingOrbits.split_three_bound
#print axioms Erdos132.ThreeDoublingOrbits.cover_injection_bound

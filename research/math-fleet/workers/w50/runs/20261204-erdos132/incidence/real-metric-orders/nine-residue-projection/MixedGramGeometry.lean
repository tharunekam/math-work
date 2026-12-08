import MixedGramBudget
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.F9MixedGram

def value (r : ℝ) (x : Coeff) : ℝ := (x.1 : ℝ) + r * (x.2 : ℝ)

theorem value_add (r : ℝ) (x y : Coeff) :
    value r (add x y) = value r x + value r y := by
  simp [value, add] <;> ring

theorem value_sub (r : ℝ) (x y : Coeff) :
    value r (sub x y) = value r x - value r y := by
  simp [value, sub] <;> ring

theorem value_mul {r : ℝ} (hr : r^2 = 3) (x y : Coeff) :
    value r (mul x y) = value r x * value r y := by
  simp [value, mul] <;> linear_combination -((x.2 : ℝ)*(y.2 : ℝ))*hr

theorem value_ne_zero {r : ℝ} (hr : r^2 = 3) {x : Coeff}
    (nonzero : norm x ≠ 0) : value r x ≠ 0 := by
  intro h
  apply nonzero
  unfold value at h
  unfold norm
  have zero : (x.1 : ℝ)^2 - 3*(x.2 : ℝ)^2 = 0 := by
    linear_combination ((x.1 : ℝ) - r*(x.2 : ℝ))*h + (x.2 : ℝ)^2*hr
  exact_mod_cast zero

def form (t a b c : ℝ) :=
  (2*t)^3 + 2*(2*t-a)*(2*t-b)*(2*t-c) -
    (2*t)*((2*t-a)^2 + (2*t-b)^2 + (2*t-c)^2)

theorem value_gram {r : ℝ} (hr : r^2 = 3) (t a b c : Coeff) :
    value r (gram t a b c) =
    form (value r t) (value r a) (value r b) (value r c) := by
  simp only [gram, twice, value_add, value_sub, value_mul hr, form]
  ring

theorem plane_zero (s t a b c x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (p₁ : s*(x₁^2+y₁^2)=t) (p₂ : s*(x₂^2+y₂^2)=t)
    (p₃ : s*(x₃^2+y₃^2)=t)
    (e₁₂ : s*((x₁-x₂)^2 + (y₁-y₂)^2)=a)
    (e₁₃ : s*((x₁-x₃)^2 + (y₁-y₃)^2)=b)
    (e₂₃ : s*((x₂-x₃)^2 + (y₂-y₃)^2)=c) : form t a b c = 0 := by
  have d₁₂ : 2*t-a=2*s*(x₁*x₂+y₁*y₂) := by linear_combination e₁₂-p₁-p₂
  have d₁₃ : 2*t-b=2*s*(x₁*x₃+y₁*y₃) := by linear_combination e₁₃-p₁-p₃
  have d₂₃ : 2*t-c=2*s*(x₂*x₃+y₂*y₃) := by linear_combination e₂₃-p₂-p₃
  have plane :
      (2*(s*(x₁^2+y₁^2)))*(2*(s*(x₂^2+y₂^2)))*(2*(s*(x₃^2+y₃^2))) +
      2*(2*s*(x₁*x₂+y₁*y₂))*(2*s*(x₁*x₃+y₁*y₃))*(2*s*(x₂*x₃+y₂*y₃)) -
      ((2*(s*(x₁^2+y₁^2)))*(2*s*(x₂*x₃+y₂*y₃))^2 +
       (2*(s*(x₂^2+y₂^2)))*(2*s*(x₁*x₃+y₁*y₃))^2 +
       (2*(s*(x₃^2+y₃^2)))*(2*s*(x₁*x₂+y₁*y₂))^2)=0 := by ring
  rw [p₁,p₂,p₃,←d₁₂,←d₁₃,←d₂₃] at plane
  unfold form
  linear_combination plane

theorem five_forbidden {r : ℝ} (hr : r^2=3) (i j k : Fin 14) :
    form 5 (value r (label i)) (value r (label j)) (value r (label k)) ≠ 0 := by
  have h := value_ne_zero hr (five i j k)
  rw [value_gram hr] at h
  simpa [value] using h

theorem four_forbidden {r : ℝ} (hr : r^2=3) (i j k : Fin 14) :
    form 4 (value r (label i)) (value r (label j)) (value r (label k)) ≠ 0 := by
  have h := value_ne_zero hr (four i j k)
  rw [value_gram hr] at h
  simpa [value] using h

end Erdos132.F9MixedGram

#print axioms Erdos132.F9MixedGram.plane_zero
#print axioms Erdos132.F9MixedGram.five_forbidden
#print axioms Erdos132.F9MixedGram.four_forbidden

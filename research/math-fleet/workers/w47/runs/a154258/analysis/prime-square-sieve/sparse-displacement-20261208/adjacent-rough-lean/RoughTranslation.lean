module

prelude
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Order
public import Init.Omega
import Init.RCases

@[expose] public section

namespace A154258.RoughTranslation

theorem square_gap (x y : Int) :
    x*x-y*y=(x-y)*(x+y) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

theorem scale_square_gap {q x y : Int} (h : q ∣ x-y) : q ∣ x*x-y*y := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a*(x+y), ?_⟩
  rw [square_gap, ha, Int.mul_assoc]

/-- Matching each original Fibonacci coordinate modulo q makes the alternative
residual congruent to the original square, also for signed index differences. -/
theorem square_residue {q m i j s t r : Int}
    (ordinary : q ∣ s-i) (squared : q ∣ t-j)
    (given : r+s+t*t=m*m+i+j*j) : q ∣ m*m-r := by
  obtain ⟨a, ha⟩ := ordinary
  obtain ⟨b, hb⟩ := scale_square_gap squared
  refine ⟨a+b, ?_⟩
  rw [Int.mul_add]
  omega

theorem excludes_test_prime {q m i j s t r : Int}
    (ordinary : q ∣ s-i) (squared : q ∣ t-j)
    (given : r+s+t*t=m*m+i+j*j) (root_unit : ¬ q ∣ m*m) : ¬ q ∣ r := by
  obtain ⟨a, ha⟩ := square_residue ordinary squared given
  rintro ⟨b, hb⟩
  apply root_unit
  refine ⟨a+b, ?_⟩
  rw [Int.mul_add]
  omega

theorem adjacent_band (m u v r : Int) (hu : 2≤u) (hU : u≤2*m)
    (hv : 2≤v) (hV : v≤2*m) (given : r+v=m*m+u) :
    m*m-2*m+1 < r ∧ r < m*m+2*m+1 := by omega

#print axioms excludes_test_prime
#print axioms adjacent_band

end A154258.RoughTranslation

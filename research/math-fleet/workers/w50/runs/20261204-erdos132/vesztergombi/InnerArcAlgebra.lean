import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.InnerArcAlgebra

/-- A unit-circle chart in which the middle ray is horizontal. Equality
of the two projections at the negative flank forces the other projection
to be nonpositive, as soon as the two adjacent chords are short. -/
theorem other_nonpositive {K A S C T x y : ℝ}
    (k : 0<K) (a : K≤2*A) (c : K≤2*C) (s : 0<S) (t : 0≤T)
    (asq : S^2=K^2-A^2) (csq : T^2=K^2-C^2)
    (left : x≤0) (tie : A*x-S*y=K*x) : C*x+T*y≤0 := by
  have a0 : 0≤A := by linarith
  have c0 : 0≤C := by linarith
  have ak : A≤K := (sq_le_sq₀ a0 k.le).mp (by nlinarith [sq_nonneg S])
  have minc : K^2≤(2*C)^2 := (sq_le_sq₀ k.le (by linarith)).mpr c
  have two : 0≤2*C^2-K*(K-A) := by
    nlinarith only [minc,mul_nonneg k.le (show 0≤2*A-K by linarith)]
  have prod : 0≤K*(K-A)*(2*C^2-K*(K-A)) :=
    mul_nonneg (mul_nonneg k.le (sub_nonneg.mpr ak)) two
  have id : (C*S)^2-((K-A)*T)^2 = K*(K-A)*(2*C^2-K*(K-A)) := by
    simp only [mul_pow,asq,csq]
    ring
  have cmp : (K-A)*T≤C*S :=
    (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr ak) t) (mul_nonneg c0 s.le)).mp (by linarith)
  have h : S*(C*x+T*y)=x*(C*S-(K-A)*T) := by
    linear_combination -T*tie
  exact nonpos_of_mul_nonpos_right (h.trans_le
    (mul_nonpos_of_nonpos_of_nonneg left (sub_nonneg.mpr cmp))) s

end Erdos132.InnerArcAlgebra

#print axioms Erdos132.InnerArcAlgebra.other_nonpositive

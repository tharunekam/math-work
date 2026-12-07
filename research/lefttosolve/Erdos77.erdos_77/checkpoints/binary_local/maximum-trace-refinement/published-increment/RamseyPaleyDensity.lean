import RamseyPaleyRadical
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

namespace Erdos77PaleyRadical

noncomputable def denominator (p q : ℝ) := (height p q)^2
noncomputable def numerator (p q : ℝ) := 5*norm p q + 2*denominator p q

private theorem den_scale (x q : ℝ) : denominator (x*q) q=denominator x 1 * q^4 := by
  unfold denominator height a b c
  ring
private theorem num_scale (x q : ℝ) : numerator (x*q) q=numerator x 1 * q^4 := by
  unfold numerator denominator norm height a b c
  ring

/-- Homogeneity transfers integer Gram certificates to every rational parameter.
Continuity then permits the algebraic optimizer. No finite word code changes
as the handle varies. -/
theorem sharp_of_integer_bounds (N : ℝ) (s : ℕ)
    (ints : ∀ p q : ℤ, 0<q → N*(denominator p q)^s ≤ (numerator p q)^s) :
    N ≤ (2+Real.sqrt 5)^s := by
  have rational (x : ℚ) : N*(denominator (x:ℝ) 1)^s ≤ (numerator (x:ℝ) 1)^s := by
    have hd : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
    have eq : (x:ℝ) * (x.den:ℝ) = x.num := by
      rw [Rat.cast_def]
      field_simp
    have h := ints x.num (x.den:ℤ) (by exact_mod_cast x.den_pos)
    push_cast at h
    rw [←eq,den_scale,num_scale,mul_pow,mul_pow,←mul_assoc] at h
    exact le_of_mul_le_mul_right h (pow_pos (pow_pos hd 4) s)
  have hlo : Continuous (fun x : ℝ => N*(denominator x 1)^s) := by
    unfold denominator height a b c
    fun_prop
  have hhi : Continuous (fun x : ℝ => (numerator x 1)^s) := by
    unfold numerator denominator height norm a b c
    fun_prop
  have h : N*(denominator optimizer 1)^s ≤ (numerator optimizer 1)^s :=
    Rat.denseRange_cast.induction_on optimizer (isClosed_le hlo hhi) rational
  have opt : numerator optimizer 1 = (2+Real.sqrt 5)*denominator optimizer 1 := by
    unfold numerator denominator
    rw [exact_ratio.2.2]
    ring
  rw [opt,mul_pow] at h
  exact le_of_mul_le_mul_right h (pow_pos (sq_pos_of_pos exact_ratio.1) s)

end Erdos77PaleyRadical
#print axioms Erdos77PaleyRadical.sharp_of_integer_bounds

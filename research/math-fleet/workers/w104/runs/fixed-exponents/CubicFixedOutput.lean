prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.RCases
import Init.Grind.Lemmas

namespace MathFleet.W23.CubicFixedOutput
open Lean.Grind

variable {K : Type} [Field K] [IsCharP K 2]

/-- A cubic norm and its Frobenius translate produce a factorization whenever
    their derivatives at increment one have the same output. -/
theorem adjacent_product {a b c e y : K}
    (h : (a+1)*(b+1)*(c+1) + a*b*c = y)
    (h' : (b+1)*(c+1)*(e+1) + b*c*e = y) :
    (a-e)*(b+c+1) = 0 := by grind

/-- For a field endomorphism σ with injective three-conjugate power map, an
    increment-one derivative at a σ-fixed output can only come from a point
    fixed by σ or translated by one by σ. -/
theorem fixed_output_split (σ : K → K)
    (hadd : ∀ u v, σ (u+v) = σ u + σ v)
    (hmul : ∀ u v, σ (u*v) = σ u * σ v)
    (hone : σ 1 = 1) (hzero : σ 0 = 0)
    (separate : ∀ {u v}, σ u = σ v → u = v)
    (norm_inj : ∀ {u v}, u*σ u*σ (σ u) = v*σ v*σ (σ v) → u=v)
    {a y : K} (hy : σ y = y)
    (h : (a+1)*(σ a+1)*(σ (σ a)+1)+a*σ a*σ (σ a) = y) :
    σ a = a ∨ σ a = a+1 := by
  have h' := congrArg σ h
  simp only [hadd,hmul,hone,hy] at h'
  rcases Field.of_mul_eq_zero (adjacent_product h h') with he | hu
  · left
    have hcyc : σ (σ (σ a)) = a := by grind
    apply norm_inj
    rw [hcyc]
    grind
  · right
    have ht : a + σ a + 1 = 0 := by
      apply separate
      simpa only [hadd,hone,hzero] using hu
    grind

/-- At output one, either of the two Frobenius cases forces a fourth-power
    fixed point. -/
theorem fourth_fixed_of_split (σ : K → K)
    (hadd : ∀ u v, σ (u+v) = σ u + σ v)
    (hone : σ 1 = 1) {a : K}
    (hs : σ a = a ∨ σ a = a+1)
    (h : (a+1)*(σ a+1)*(σ (σ a)+1)+a*σ a*σ (σ a) = 1) :
    a^4 = a := by
  rcases hs with h0 | h1
  · rw [h0,h0] at h
    grind
  · have h2 : σ (σ a) = a := by rw [h1,hadd,hone,h1]; grind
    rw [h2,h1] at h
    grind

/-- An exact root test for an output fixed by the endomorphism. -/
theorem fixed_output_roots_iff (σ : K → K)
    (hadd : ∀ u v, σ (u+v) = σ u + σ v)
    (hmul : ∀ u v, σ (u*v) = σ u * σ v)
    (hone : σ 1 = 1) (hzero : σ 0 = 0)
    (separate : ∀ {u v}, σ u = σ v → u = v)
    (norm_inj : ∀ {u v}, u*σ u*σ (σ u) = v*σ v*σ (σ v) → u=v)
    {a y : K} (hy : σ y = y) :
    (a+1)*(σ a+1)*(σ (σ a)+1)+a*σ a*σ (σ a) = y ↔
      (σ a = a ∧ y = a^2+a+1) ∨ (σ a = a+1 ∧ y = a^2+a) := by
  constructor
  · intro h
    rcases fixed_output_split σ hadd hmul hone hzero separate norm_inj hy h with ha | hb
    · left
      refine ⟨ha, ?_⟩
      rw [ha,ha] at h
      grind
    · right
      refine ⟨hb, ?_⟩
      have hc : σ (σ a) = a := by rw [hb,hadd,hone,hb]; grind
      rw [hc,hb] at h
      grind
  · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · rw [ha,ha]
      grind
    · have hc : σ (σ a) = a := by rw [hb,hadd,hone,hb]; grind
      rw [hc,hb]
      grind

#print axioms fixed_output_roots_iff
#print axioms adjacent_product
#print axioms fixed_output_split
#print axioms fourth_fixed_of_split
end MathFleet.W23.CubicFixedOutput

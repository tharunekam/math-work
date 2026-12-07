import SignedValuationDomination
import Mathlib.Analysis.Complex.Basic

namespace Erdos132.SignedEquilateral
open scoped ComplexConjugate

/-- The actual quotient of two sides meeting at a corner of an equilateral
triangle satisfies X²-X+1=0, with either orientation allowed. -/
theorem ratio_quadratic (a X Y : ℂ) (nonzero : X≠0) (link : a*X=Y)
    (equal : ‖Y‖=‖X‖) (base : ‖Y-X‖=‖X‖) : a^2-a+1=0 := by
  have nx : ‖X‖≠0 := norm_ne_zero_iff.mpr nonzero
  have first : ‖a‖=1 := by
    apply mul_right_cancel₀ nx
    rw [←norm_mul,link,one_mul,equal]
  have second : ‖a-1‖=1 := by
    apply mul_right_cancel₀ nx
    rw [←norm_mul,sub_mul,one_mul,link,one_mul,base]
  have ac := Complex.normSq_eq_norm_sq a
  have sc := Complex.normSq_eq_norm_sq (a-1)
  rw [first,one_pow] at ac
  rw [second,one_pow] at sc
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,
    Complex.one_im,sub_zero] at ac sc
  have real : 2*a.re=1 := by nlinarith
  apply Complex.ext
  · simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.zero_re]
    nlinarith [congrArg (fun x : ℝ => x*a.re) real]
  · simp only [pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.one_im,Complex.zero_im]
    linear_combination a.im*real

/-- A sign specialization of one actual equilateral ratio forces exactly
the negative sign and residue characteristic three. -/
theorem forces_three {R F : Type*} [CommRing R] [Field F] (emb : R →+* ℂ)
    (inj : Function.Injective emb) (φ : R →+* F) (a : R) (X Y : ℂ)
    (nonzero : X≠0) (link : emb a*X=Y) (equal : ‖Y‖=‖X‖) (base : ‖Y-X‖=‖X‖)
    (sgn : φ a=1 ∨ φ a= -1) : φ a= -1 ∧ (3:F)=0 := by
  have p : a^2-a+1=0 := by
    apply inj
    simpa only [map_pow,map_add,map_sub,map_zero,map_one] using ratio_quadratic (emb a) X Y nonzero link equal base
  have q := congrArg φ p
  simp only [map_pow,map_add,map_sub,map_zero,map_one] at q
  rcases sgn with pos|neg
  · rw [pos] at q
    exact False.elim ((one_ne_zero : (1:F)≠0) (by simpa using q))
  · refine ⟨neg,?_⟩
    rw [neg] at q
    linear_combination q

/-- The coordinate residue field of the *dominating valuation* is itself
forced to have characteristic three. Therefore the three-point coset
argument works even if its residue field is strictly larger than the
field of the original sign specialization. -/
theorem valuation_three {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (emb : K →+* ℂ) (a : v.valuationSubring) (X Y : ℂ)
    (nonzero : X≠0) (link : emb (a:K)*X=Y) (equal : ‖Y‖=‖X‖) (base : ‖Y-X‖=‖X‖)
    (sgn : SignedKrullLevel.red v a=1 ∨ SignedKrullLevel.red v a= -1) :
    (3:SignedKrullLevel.Residue v)=0 := by
  let g := emb.comp v.valuationSubring.toSubring.subtype
  have inj : Function.Injective g := emb.injective.comp Subtype.val_injective
  exact (forces_three g inj (SignedKrullLevel.red v) a X Y nonzero link equal base sgn).2

end Erdos132.SignedEquilateral

#print axioms Erdos132.SignedEquilateral.ratio_quadratic
#print axioms Erdos132.SignedEquilateral.forces_three
#print axioms Erdos132.SignedEquilateral.valuation_three

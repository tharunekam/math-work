import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

open Polynomial IntermediateField AdjoinRoot
open scoped QuadraticAlgebra

namespace BealCM

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def iPolynomial (R : Type*) [CommRing R] : R[X] := X^2+1

private theorem iPolynomial_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (iPolynomial R).Monic := by unfold iPolynomial; monicity!

theorem three_adic_iPolynomial_irreducible :
    Irreducible (iPolynomial (ZMod 3)) ∧ Irreducible (iPolynomial ℚ_[3]) := by
  have hred : Irreducible (iPolynomial (ZMod 3)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have d : (iPolynomial (ZMod 3)).natDegree=2 := by unfold iPolynomial; compute_degree!
      rw [d]; decide
    · have hn : ∀ z : ZMod 3, z^2+1≠0 := by decide
      simpa [iPolynomial,IsRoot] using hn
  have hR : Irreducible (iPolynomial ℤ_[3]) :=
    Polynomial.Monic.irreducible_of_irreducible_map (PadicInt.toZMod (p := 3))
      _ (iPolynomial_monic _) (by simpa [iPolynomial] using hred)
  have hK := ((iPolynomial_monic ℤ_[3]).isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ_[3])).mp hR
  exact ⟨hred,by simpa [iPolynomial] using hK⟩

/-- The concrete quadratic local field Q₃(i), with its multiplication
implemented by pairs of 3-adic coefficients. Its defining polynomial has
irreducible degree-two reduction over F₃. -/
abbrev ThreeQuadratic := QuadraticAlgebra ℚ_[3] (-1) 0

instance three_i_field_data : Fact (∀ r : ℚ_[3], r^2≠(-1:ℚ_[3])+0*r) := by
  have h : Irreducible ((X:ℚ_[3][X])^2-C (-1)) := by
    simpa [iPolynomial] using three_adic_iPolynomial_irreducible.2
  exact ⟨by simpa using pow_ne_of_irreducible_X_pow_sub_C h (dvd_refl 2) (by decide : 2≠1)⟩

def threeI : ThreeQuadratic := ⟨0,1⟩

theorem three_i_squared : threeI^2=(-1:ThreeQuadratic) := by
  ext <;> simp [threeI,pow_two]

theorem three_i_primitive : IsPrimitiveRoot threeI 4 := by
  have h₄ : threeI^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,three_i_squared]; norm_num
  have h₂ : threeI^2≠1 := by rw [three_i_squared]; norm_num
  have hd := orderOf_dvd_of_pow_eq_one h₄
  have hn : ¬orderOf threeI∣2 := fun h => h₂ (orderOf_dvd_iff_pow_eq_one.mp h)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hn4 := Nat.le_of_dvd (by decide : 0<4) hd
  generalize hk : orderOf threeI=n at *
  interval_cases n <;> norm_num at *

private theorem no_square_signed_three (a : ℚ_[3]) :
    a^2≠3 ∧ a^2≠-3 := by
  have hn : a^4≠(3:ℚ_[3])^2 := by
    intro h
    have hv := congrArg Padic.valuation h
    rw [Padic.valuation_pow,Padic.valuation_pow,Padic.valuation_p] at hv
    omega
  constructor <;> intro h <;> apply hn <;>
    rw [show (4:ℕ)=2*2 by decide,pow_mul,h] <;> ring

/-- Three remains nonsquare in Q₃(i), by directly separating real and
imaginary parts. No unramified-extension theorem is assumed. -/
theorem no_three_square_in_quadratic (a : ThreeQuadratic) : a^2≠3 := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  have hr := congrArg QuadraticAlgebra.re h
  have him : 2*a.re*a.im=0 := by
    simpa [pow_two,mul_comm,mul_left_comm,two_mul,add_mul] using hi
  have hre : a.re^2-a.im^2=3 := by simpa [pow_two,sub_eq_add_neg] using hr
  rcases mul_eq_zero.mp him with ha|hb
  · have ha' : a.re=0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    rw [ha'] at hre
    exact (no_square_signed_three a.im).2 (by linear_combination -hre)
  · rw [hb] at hre
    exact (no_square_signed_three a.re).1 (by simpa using hre)

/-- A characteristically even Kummer irreducibility step: if neither a nor
-a is a square in K, a square root of a cannot be square in the quadratic
extension either, because its norm is -a. -/
theorem quartic_irreducible_of_signed_nonsquares {K : Type*} [Field K] (a : K)
    (ha : ∀ b : K, b^2≠a) (hna : ∀ b : K, b^2≠-a) :
    Irreducible ((X:K[X])^4-C a) := by
  change Irreducible ((X:K[X])^(2*2)-C a)
  apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_two ha)
  intro E _ _ x hx
  have hint : IsIntegral K x := not_not.mp fun h ↦ by
    simpa only [degree_zero,degree_X_pow_sub_C (by decide : 0<2),WithBot.natCast_ne_bot]
      using congrArg degree (hx.symm.trans (dif_neg h))
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  apply hna (Algebra.norm K b)
  rw [← map_pow,hb,← adjoin.powerBasis_gen hint,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen,hx]

theorem three_quartic_irreducible : Irreducible ((X:ThreeQuadratic[X])^4-C 3) := by
  apply quartic_irreducible_of_signed_nonsquares 3 no_three_square_in_quadratic
  intro b h
  apply no_three_square_in_quadratic (b*threeI)
  rw [mul_pow,h,three_i_squared]
  ring

/-- Some actual automorphism of the splitting field sends kappa to i*kappa.
Thus the scalar that acts on the invariant differential has order four,
even after adjoining the quadratic unramified residue centre. -/
theorem three_quartic_differential_generator {L : Type*} [Field L] [Algebra ThreeQuadratic L]
    [IsSplittingField ThreeQuadratic L ((X:ThreeQuadratic[X])^4-C 3)]
    (κ : L) (hκ : κ^4=algebraMap ThreeQuadratic L 3) :
    ∃ σ : L ≃ₐ[ThreeQuadratic] L,
      σ κ=algebraMap ThreeQuadratic L threeI*κ ∧ IsPrimitiveRoot (σ κ/κ) 4 := by
  let e := autEquivZmod three_quartic_irreducible L three_i_primitive
  let σ := e.symm (Multiplicative.ofAdd (1:ZMod 4))
  have hs : σ κ=algebraMap ThreeQuadratic L threeI*κ := by
    simpa [σ,e,Algebra.smul_def] using
      autEquivZmod_symm_apply_intCast three_quartic_irreducible L hκ three_i_primitive (1:ℤ)
  have hn : κ≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at hκ
    have hz : (0:L)=3 := by simpa using hκ
    exact (by norm_num : (0:L)≠3) hz
  refine ⟨σ,hs,?_⟩
  rw [hs,mul_div_cancel_right₀ _ hn]
  exact three_i_primitive.map_of_injective (algebraMap ThreeQuadratic L).injective

#print axioms three_adic_iPolynomial_irreducible
#print axioms three_i_primitive
#print axioms no_three_square_in_quadratic
#print axioms three_quartic_irreducible
#print axioms three_quartic_differential_generator
end BealCM

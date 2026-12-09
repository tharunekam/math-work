import FiveRegisteredPointedUnits
import FiveChosenRootInertia
import FiveRegisteredFunctionAction
import FiveMappedOddEquation

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open GeometricOdd InertiaSupport
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A transcendental coordinate stays faithful on polynomials from
every injectively embedded coefficient subring. -/
theorem embedded_polynomial_injective {R K F : Type*}
    [CommRing R] [Field K] [Field F] [Algebra K F]
    (f : R →+* K) (injective : Function.Injective f)
    (X : F) (transcendental : Transcendental K X) :
    Function.Injective (fun P : R[X] =>
      (P.map ((algebraMap K F).comp f)).eval X) := by
  intro P Q equality
  apply Polynomial.map_injective f injective
  apply (transcendental_iff_injective.mp transcendental)
  change ((P.map f).map (algebraMap K F)).eval X =
    ((Q.map f).map (algebraMap K F)).eval X
  simpa only [Polynomial.map_map] using equality

/-- The actual registered Frey function field has a monic reciprocal
model with the same chosen roots as the two inertia generators. All
coordinate denominators are nonzero and the new abscissa is transcendental. -/
theorem registered_reciprocal_model_with_near (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    {E : Type*} [Field E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let b := betaB a
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    letI : Algebra E F := c.toAlgebra
    let h := c.comp f
    let U := g (xcoord P)
    let W := g (ycoord P)
    ∃ (s : ℤ_[5]) (r D : Fin 5 → R) (bi : R) (A : Rˣ) (V : Fin 4 → Rˣ),
      b * bi = 1 ∧
      (∀ j, (5 : R) ∣ r j - b * zetaB a ^ j.val) ∧
      (∀ j, lambda * D j = r j - r 0) ∧ D 0 = 0 ∧
      (A : R) = (r 0 - constant a s) * bi ∧
      (∀ j, (V j : R) = D j.succ * bi) ∧
      wildAutomorphism a (r 0) = r 1 ∧ tameAutomorphism a i hi (r 0) = r 0 ∧
      (oddBranch lambda A V).map (residue a) = X ^ 5 - X ∧
      residue a (oddScale A V : R) = -1 ∧ residue a (V 0 : R) = 1 ∧
      (D 1 * bi) * oddRoots lambda A V 1 = (oddScale A V : R) ∧
      let x := (U - h (r 0)) / h (lambda * b)
      let v := W / h (eta a ^ 5 * b ^ 3)
      let L := h (oddScale A V : R)
      let X := L / x
      let Y := L ^ 2 * v / x ^ 3
      Y ^ 2 = ((oddBranch lambda A V).map h).eval X ∧
      x ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 ∧ Transcendental E X := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  let lambda := zetaB a - 1
  let b := betaB a
  let P := sextic (k : E) (-12 * (y : E))
  have : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  let : Algebra E F := c.toAlgebra
  let h := c.comp f
  let U := g (xcoord P)
  let W := g (ycoord P)
  obtain ⟨s, r, D, factor, small, clustered, _, differences, reduced, near, roots⟩ :=
    registered_full_sextic y k hc
  obtain ⟨bi, A, V, inverse, zeroD, valueA, valueV, closed, pole⟩ :=
    registered_pointed_units y hc s r D small clustered differences reduced
  obtain ⟨wild_root, tame_root⟩ := chosen_galois_roots y k hc i hi r near roots
  have residue_inverse : residue a b * residue a bi = 1 := by
    simpa only [map_mul, map_one] using congrArg (residue a) inverse
  have residueA : residue a (A : R) = 1 := by
    rw [valueA, map_mul, map_sub, clustered, small, sub_zero, residue_inverse]
  have residueV (j : Fin 4) : residue a (V j : R) = (j.succ.val : ZMod 5) := by
    rw [valueV, map_mul, reduced]
    calc
      _ = (residue a b * residue a bi) * (j.succ.val : ZMod 5) := by ring
      _ = _ := by rw [residue_inverse, one_mul]
  have residueD : residue a (V 0 : R) = 1 := residueV 0
  obtain ⟨residueL, _, _⟩ := odd_branch_reduction (residue a) lambda A V
    (by simp [lambda]) residueA residueV
  have hinj : Function.Injective h := c.injective.comp injective
  have lambda_nonzero : h lambda ≠ 0 := by
    simpa only [map_zero] using
      hinj.ne (sub_ne_zero.mpr (registered_zeta_ne_one y hc))
  have beta_nonzero : h b ≠ 0 := by
    have unit : h b * h bi = 1 := by rw [← map_mul, inverse, map_one]
    intro zero
    rw [zero, zero_mul] at unit
    exact zero_ne_one unit
  have eta_nonzero : h (eta a) ≠ 0 := by
    intro zero
    apply lambda_nonzero
    rw [← eta_square a, map_pow, zero, zero_pow (by decide)]
  have abscissa_scale : h (lambda * b) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero lambda_nonzero beta_nonzero
  have ordinate_scale : h (eta a ^ 5 * b ^ 3) ≠ 0 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero 5 eta_nonzero) (pow_ne_zero 3 beta_nonzero)
  obtain ⟨original, W_nonzero, U_nonscalar⟩ := fraction_curve_coordinates (F := F) P
  have integer_coefficients (n : ℤ) : h (constant a (n : ℤ_[5])) = (n : F) := by
    change h (constantHom a (n : ℤ_[5])) = _
    simp
  have parameter : h (constant a a) = -12 * (y : F) := by
    change h (constantHom a (-12 * (y : ℤ_[5]))) = _
    simp
  have original_equation : W ^ 2 =
      (sextic (h (constant a (k : ℤ_[5]))) (h (constant a a))).eval U := by
    simpa [P, map_sextic, integer_coefficients, parameter] using original
  let x := (U - h (r 0)) / h (lambda * b)
  let v := W / h (eta a ^ 5 * b ^ 3)
  let L := h (oddScale A V : R)
  let X := L / x
  let Y := L ^ 2 * v / x ^ 3
  have x_nonzero : x ≠ 0 := div_ne_zero (U_nonscalar (f (r 0))) abscissa_scale
  have v_nonzero : v ≠ 0 := div_ne_zero W_nonzero ordinate_scale
  have L_nonzero : L ≠ 0 := ((oddScale A V).isUnit.map h).ne_zero
  have Y_nonzero : Y ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 L_nonzero) v_nonzero) (pow_ne_zero 3 x_nonzero)
  have equation : Y ^ 2 = ((oddBranch lambda A V).map h).eval X :=
    mapped_odd_equation h (constant a (k : ℤ_[5])) (constant a a)
      (r 0) (constant a s) lambda b bi (eta a) r D A V inverse (eta_square a)
      lambda_nonzero differences factor valueA zeroD valueV U W original_equation x_nonzero
  have U_transcendental : Transcendental E U := fraction_abscissa_transcendental P
  have scale_nonzero : f ((oddScale A V : R) * (lambda * b)) ≠ 0 := by
    intro zero
    have hz := congrArg c zero
    have product : L * h (lambda * b) = 0 := by
      simpa only [map_mul, map_zero] using hz
    exact mul_ne_zero L_nonzero abscissa_scale product
  have X_formula : X =
      c (f ((oddScale A V : R) * (lambda * b))) / (U - c (f (r 0))) := by
    change L / ((U - h (r 0)) / h (lambda * b)) =
      h ((oddScale A V : R) * (lambda * b)) / (U - h (r 0))
    rw [map_mul]
    field_simp [abscissa_scale, U_nonscalar (f (r 0))]
    ring
  have X_transcendental : Transcendental E X := by
    rw [X_formula]
    exact reciprocal_abscissa_transcendental U (f (r 0))
      (f ((oddScale A V : R) * (lambda * b))) U_transcendental scale_nonzero
  exact ⟨s, r, D, bi, A, V, inverse, near, differences, zeroD, valueA, valueV,
    wild_root, tame_root, closed, residueL, residueD, pole, equation, x_nonzero, v_nonzero,
    Y_nonzero, X_transcendental⟩

/-- The established reciprocal-model interface follows from the same
chosen-root construction while retaining its original statement. -/
theorem registered_reciprocal_model (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    {E : Type*} [Field E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let b := betaB a
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    letI : Algebra E F := c.toAlgebra
    let h := c.comp f
    let U := g (xcoord P)
    let W := g (ycoord P)
    ∃ (s : ℤ_[5]) (r D : Fin 5 → R) (bi : R) (A : Rˣ) (V : Fin 4 → Rˣ),
      b * bi = 1 ∧
      (∀ j, lambda * D j = r j - r 0) ∧ D 0 = 0 ∧
      (A : R) = (r 0 - constant a s) * bi ∧
      (∀ j, (V j : R) = D j.succ * bi) ∧
      wildAutomorphism a (r 0) = r 1 ∧ tameAutomorphism a i hi (r 0) = r 0 ∧
      (oddBranch lambda A V).map (residue a) = X ^ 5 - X ∧
      residue a (oddScale A V : R) = -1 ∧ residue a (V 0 : R) = 1 ∧
      (D 1 * bi) * oddRoots lambda A V 1 = (oddScale A V : R) ∧
      let x := (U - h (r 0)) / h (lambda * b)
      let v := W / h (eta a ^ 5 * b ^ 3)
      let L := h (oddScale A V : R)
      let X := L / x
      let Y := L ^ 2 * v / x ^ 3
      Y ^ 2 = ((oddBranch lambda A V).map h).eval X ∧
      x ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 ∧ Transcendental E X := by
  obtain ⟨s, r, D, bi, A, V, inverse, _, rest⟩ :=
    registered_reciprocal_model_with_near y k hc i hi f injective
  exact ⟨s, r, D, bi, A, V, inverse, rest⟩

#print axioms embedded_polynomial_injective
#print axioms registered_reciprocal_model_with_near
#print axioms registered_reciprocal_model
end
end BealCM.FiveFibre.IntegralTower

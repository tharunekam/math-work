import FiveClassMapFunctor
import FiveHorizontalConjugatePair

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre
noncomputable section

/-- The actual hyperelliptic involution of the affine quadratic coordinate ring. -/
def hyperellipticCurve {k : Type*} [Field k] (c : k) :
    CurveRing c ≃+* CurveRing c where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> simp
  right_inv z := by
    apply QuadraticAlgebra.ext <;> simp
  map_add' z w := by
    apply QuadraticAlgebra.ext <;> simp
  map_mul' z w := by
    apply QuadraticAlgebra.ext <;>
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

theorem hyperelliptic_coordinates {k : Type*} [Field k] (c : k) :
    hyperellipticCurve c (fibreX c) = fibreX c ∧
    hyperellipticCurve c (fibreY c) = -fibreY c ∧
    ∀ a : k, hyperellipticCurve c (constantMap c a) = constantMap c a := by
  refine ⟨?_, ?_, ?_⟩
  · apply QuadraticAlgebra.ext <;> simp [hyperellipticCurve, fibreX]
  · apply QuadraticAlgebra.ext <;> simp [hyperellipticCurve, fibreY]
  · intro a
    apply QuadraticAlgebra.ext <;> simp [hyperellipticCurve, constantMap]

theorem hyperelliptic_point_map {k : Type*} [Field k] (c u v : k) :
    Ideal.map (hyperellipticCurve c).toRingHom (pointIdeal c u v) =
      pointIdeal c u (-v) := by
  rw [pointIdeal, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  simp only [map_sub, (hyperelliptic_coordinates c).1,
    (hyperelliptic_coordinates c).2.1, (hyperelliptic_coordinates c).2.2]
  rw [show -fibreY c - constantMap c v = -(fibreY c + constantMap c v) by ring,
    Ideal.span_singleton_neg]
  simp only [pointIdeal, map_neg, sub_neg_eq_add]

theorem hyperelliptic_point_pair {k : Type*} [Field k] [CharP k 5]
    (c u v : k) (equation : v ^ 2 = u ^ 5 - u + c) :
    pointIdeal c u v * pointIdeal c u (-v) =
      Ideal.span {fibreX c - constantMap c u} := by
  have derivative : (branchPolynomial c).derivative.eval u = -1 := by
    have five : (5 : k[X]) = 0 := CharP.cast_eq_zero _ 5
    simp [branchPolynomial, derivative_X_pow, five]
  have unit : IsUnit ((branchPolynomial c).derivative.eval u) := by
    rw [derivative]
    exact isUnit_neg.mpr isUnit_one
  have curve : v ^ 2 = (branchPolynomial c).eval u := by
    simpa [branchPolynomial] using equation
  have pair := FormalPicard.horizontal_pair_on_model (branchPolynomial c) u v curve unit
  dsimp only at pair
  simpa only [pointIdeal, map_sub, map_neg, sub_neg_eq_add] using pair

def hyperellipticNorm {k : Type*} [Field k] (c : k) :
    Ideal (CurveRing c) →* Ideal (CurveRing c) where
  toFun I := I * I.map (hyperellipticCurve c).toRingHom
  map_one' := by simp
  map_mul' I J := by
    simp only [Ideal.map_mul]
    ac_rfl

/-- Every nonzero ideal times its actual hyperelliptic conjugate is principal. -/
theorem hyperelliptic_norm_principal {k : Type*} [Field k] [CharP k 5]
    [IsAlgClosed k] (c : k) (I : Ideal (CurveRing c)) (nonzero : I ≠ ⊥) :
    ∃ z : CurveRing c, hyperellipticNorm c I = Ideal.span {z} := by
  haveI := geometric_curve_dedekind c
  have prime_pair (P : Ideal (CurveRing c)) (maximal : P.IsMaximal) :
      ∃ z : CurveRing c, hyperellipticNorm c P = Ideal.span {z} := by
    haveI := maximal
    obtain ⟨u, v, equation, rfl⟩ := every_maximal_is_point c P
    refine ⟨fibreX c - constantMap c u, ?_⟩
    change pointIdeal c u v *
      Ideal.map (hyperellipticCurve c).toRingHom (pointIdeal c u v) = _
    rw [hyperelliptic_point_map]
    exact hyperelliptic_point_pair c u v equation
  have factorization (factors : Multiset (Ideal (CurveRing c)))
      (maximal : ∀ P ∈ factors, P.IsMaximal) :
      ∃ z : CurveRing c, hyperellipticNorm c factors.prod = Ideal.span {z} := by
    induction factors using Multiset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | cons P factors ih =>
        obtain ⟨a, ha⟩ := prime_pair P (maximal P (by simp))
        obtain ⟨b, hb⟩ := ih (fun Q member => maximal Q (by simp [member]))
        refine ⟨a * b, ?_⟩
        rw [Multiset.prod_cons, map_mul, ha, hb, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨z, principal⟩ := factorization (UniqueFactorizationMonoid.normalizedFactors I) (by
    intro P member
    obtain ⟨prime, divides⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp member
    exact prime.isMaximal (fun zero =>
      nonzero (le_bot_iff.mp (zero ▸ divides))))
  exact ⟨z, by simpa [Ideal.prod_normalizedFactors_eq_self nonzero] using principal⟩

/-- The hyperelliptic involution induces inversion on the whole affine class group. -/
theorem hyperelliptic_class_inverse {k : Type*} [Field k] [CharP k 5]
    [IsAlgClosed k] (c : k) (D : ClassGroup (CurveRing c)) :
    classEnd (hyperellipticCurve c).toRingHom (hyperellipticCurve c).injective D = D⁻¹ := by
  haveI := geometric_curve_dedekind c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  apply eq_inv_iff_mul_eq_one.mpr
  rw [classEnd_integral, ← map_mul]
  let J := mappedIdeal (hyperellipticCurve c).toRingHom (hyperellipticCurve c).injective I * I
  change ClassGroup.mk0 J = 1
  apply (ClassGroup.mk0_eq_one_iff J.property).mpr
  obtain ⟨z, principal⟩ := hyperelliptic_norm_principal c I.val
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
  refine ⟨⟨z, ?_⟩⟩
  change I.val.map (hyperellipticCurve c).toRingHom * I.val = Ideal.span {z}
  rw [mul_comm]
  exact principal

/-- The original tame action squares to class inversion for every affine class. -/
theorem tame_square_class_inverse {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c r i : k) (reflection : r ^ 5 - r = -2 * c) (square : i ^ 2 = -1)
    (D : ClassGroup (CurveRing c)) :
    classEnd (tameReflect c r i reflection square)
      (tameReflect_injective c r i reflection square)
      (classEnd (tameReflect c r i reflection square)
        (tameReflect_injective c r i reflection square) D) = D⁻¹ := by
  haveI := geometric_curve_dedekind c
  let action := tameReflect c r i reflection square
  have relation : action.comp action = (hyperellipticCurve c).toRingHom := by
    apply RingHom.ext
    intro z
    exact five_curve_tame_square c r i reflection square z
  change classMap action (tameReflect_injective c r i reflection square)
    (classMap action (tameReflect_injective c r i reflection square) D) = _
  rw [classMap_comp, relation]
  exact hyperelliptic_class_inverse c D

#print axioms hyperelliptic_coordinates
#print axioms hyperelliptic_point_map
#print axioms hyperelliptic_point_pair
#print axioms hyperelliptic_norm_principal
#print axioms hyperelliptic_class_inverse
#print axioms tame_square_class_inverse

end
end BealCM.FiveFibre

import FiveClosedInversion
import FiveCoordinateActions

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5]

/-- The original negative translation, bundled with its opposite as inverse. -/
def standardWildCurve : CurveRing (0 : k) ≃+* CurveRing (0 : k) where
  toFun := wildShift (0 : k) (-1) (by norm_num)
  invFun := wildShift (0 : k) 1 (by norm_num)
  left_inv z := by
    simpa using shift_then_opposite (0 : k) (-1) (by norm_num) (by norm_num) z
  right_inv z := by
    simpa using shift_then_opposite (0 : k) 1 (by norm_num) (by norm_num) z
  map_add' := (wildShift (0 : k) (-1) (by norm_num)).map_add
  map_mul' := (wildShift (0 : k) (-1) (by norm_num)).map_mul

/-- The original tame reflection, bundled using its proved fourth iterate. -/
def standardTameCurve (i : k) (square : i ^ 2 = -1) :
    CurveRing (0 : k) ≃+* CurveRing (0 : k) where
  toFun := tameReflect (0 : k) 0 i (by ring) square
  invFun := fun z =>
    tameReflect (0 : k) 0 i (by ring) square
      (tameReflect (0 : k) 0 i (by ring) square
        (tameReflect (0 : k) 0 i (by ring) square z))
  left_inv := tameReflect_four (0 : k) 0 i (by ring) square
  right_inv := tameReflect_four (0 : k) 0 i (by ring) square
  map_add' := (tameReflect (0 : k) 0 i (by ring) square).map_add
  map_mul' := (tameReflect (0 : k) 0 i (by ring) square).map_mul

theorem standard_tame_curve_coordinates (i : k) (square : i ^ 2 = -1) :
    standardTameCurve k i square (fibreX (0 : k)) = -fibreX (0 : k) ∧
    standardTameCurve k i square (fibreY (0 : k)) =
      constantMap (0 : k) i * fibreY (0 : k) ∧
    ∀ a : k, standardTameCurve k i square (constantMap (0 : k) a) =
      constantMap (0 : k) a := by
  refine ⟨?_, ?_, ?_⟩
  · apply QuadraticAlgebra.ext
    · change (Polynomial.X : k[X]).comp (Polynomial.C 0 - Polynomial.X) =
        -(Polynomial.X : k[X])
      simp
    · change Polynomial.C i * (0 : k[X]).comp (Polynomial.C 0 - Polynomial.X) = -0
      simp
  · have coordinates :
        standardTameCurve k i square (fibreY (0 : k)) =
          (⟨0, Polynomial.C i⟩ : CurveRing (0 : k)) := by
      apply QuadraticAlgebra.ext
      · change (0 : k[X]).comp (Polynomial.C 0 - Polynomial.X) = 0
        simp
      · change Polynomial.C i * (1 : k[X]).comp (Polynomial.C 0 - Polynomial.X) =
          Polynomial.C i
        simp
    rw [coordinates]
    apply QuadraticAlgebra.ext <;>
      simp [constantMap, fibreY, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  · intro a
    apply QuadraticAlgebra.ext
    · change (Polynomial.C a).comp (Polynomial.C 0 - Polynomial.X) = Polynomial.C a
      simp
    · change Polynomial.C i * (0 : k[X]).comp (Polynomial.C 0 - Polynomial.X) = 0
      simp

theorem standard_tame_curve_order (i : k) (square : i ^ 2 = -1) :
    standardTameCurve k i square ^ 4 = 1 := by
  apply RingEquiv.ext
  intro z
  exact tameReflect_four (0 : k) 0 i (by ring) square z

def standardWild : ClosedFunctionField k ≃+* ClosedFunctionField k :=
  IsFractionRing.ringEquivOfRingEquiv (standardWildCurve k)

def standardTame (i : k) (square : i ^ 2 = -1) :
    ClosedFunctionField k ≃+* ClosedFunctionField k :=
  IsFractionRing.ringEquivOfRingEquiv (standardTameCurve k i square)

theorem standard_wild_integral (z : CurveRing (0 : k)) :
    standardWild k (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) z) =
      algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
        (wildShift (0 : k) (-1) (by norm_num) z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (standardWildCurve k) z

theorem standard_tame_integral (i : k) (square : i ^ 2 = -1) (z : CurveRing (0 : k)) :
    standardTame k i square (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) z) =
      algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
        (tameReflect (0 : k) 0 i (by ring) square z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (standardTameCurve k i square) z

theorem standard_wild_coordinates :
    standardWild k (closedX k) = closedX k - 1 ∧
    standardWild k (closedY k) = closedY k ∧
    ∀ a : k, standardWild k (closedConstants k a) = closedConstants k a := by
  obtain ⟨abscissa, ordinate, coefficients⟩ :=
    wildShift_coordinates (0 : k) (-1) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · change standardWild k
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreX (0 : k))) = _
    rw [standard_wild_integral, abscissa, map_add]
    simp [closedX, constantMap, sub_eq_add_neg]
  · change standardWild k
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreY (0 : k))) = _
    rw [standard_wild_integral, ordinate]
    rfl
  · intro a
    change standardWild k
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (constantMap (0 : k) a)) = _
    rw [standard_wild_integral, coefficients]
    rfl

theorem standard_tame_coordinates (i : k) (square : i ^ 2 = -1) :
    standardTame k i square (closedX k) = -closedX k ∧
    standardTame k i square (closedY k) = closedConstants k i * closedY k ∧
    ∀ a : k, standardTame k i square (closedConstants k a) = closedConstants k a := by
  obtain ⟨abscissa, ordinate, coefficients⟩ := standard_tame_curve_coordinates k i square
  refine ⟨?_, ?_, ?_⟩
  · change standardTame k i square
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreX (0 : k))) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
      (standardTameCurve k i square (fibreX (0 : k))) = _
    rw [abscissa, map_neg]
    rfl
  · change standardTame k i square
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (fibreY (0 : k))) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
      (standardTameCurve k i square (fibreY (0 : k))) = _
    rw [ordinate, map_mul]
    rfl
  · intro a
    change standardTame k i square
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (constantMap (0 : k) a)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
      (standardTameCurve k i square (constantMap (0 : k) a)) = _
    rw [coefficients]
    rfl

theorem standard_wild_order : standardWild k ^ 5 = 1 := by
  haveI : CharP (ClosedFunctionField k) 5 :=
    charP_of_injective_ringHom (closedConstants k).injective 5
  have characteristic : (5 : ClosedFunctionField k) = 0 :=
    CharP.cast_eq_zero (ClosedFunctionField k) 5
  have equality :
      (standardWild k ^ 5).toRingHom = (RingEquiv.refl (ClosedFunctionField k)).toRingHom := by
    apply closed_field_hom_ext
    · intro a
      change standardWild k (standardWild k (standardWild k (standardWild k
        (standardWild k (closedConstants k a))))) = closedConstants k a
      simp only [(standard_wild_coordinates k).2.2]
    · change standardWild k (standardWild k (standardWild k (standardWild k
        (standardWild k (closedX k))))) = closedX k
      simp only [(standard_wild_coordinates k).1, map_sub, map_one]
      linear_combination -characteristic
    · change standardWild k (standardWild k (standardWild k (standardWild k
        (standardWild k (closedY k))))) = closedY k
      simp only [(standard_wild_coordinates k).2.1]
  apply RingEquiv.ext
  intro z
  exact RingHom.congr_fun equality z

theorem standard_tame_order (i : k) (square : i ^ 2 = -1) :
    standardTame k i square ^ 4 = 1 := by
  change (IsFractionRing.ringEquivOfRingEquivHom
    (CurveRing (0 : k)) (ClosedFunctionField k) (standardTameCurve k i square)) ^ 4 = 1
  rw [← map_pow, standard_tame_curve_order, map_one]

#print axioms standard_tame_curve_coordinates
#print axioms standard_tame_curve_order
#print axioms standard_wild_integral
#print axioms standard_tame_integral
#print axioms standard_wild_coordinates
#print axioms standard_tame_coordinates
#print axioms standard_wild_order
#print axioms standard_tame_order

end
end BealCM.FiveFibre.CommonOpen

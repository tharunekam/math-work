import FiveClosedOpenClasses
import FiveClosedActionRestrictions

open scoped BigOperators

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5]

theorem standard_wild_power_x (n : Nat) :
    (standardWild k ^ n) (closedX k) = closedX k - (n : ClosedFunctionField k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ']
      change standardWild k ((standardWild k ^ n) (closedX k)) =
        closedX k - (n + 1 : Nat)
      rw [ih, map_sub, map_natCast, (standard_wild_coordinates k).1, Nat.cast_add,
        Nat.cast_one]
      ring

theorem standard_wild_power_y (n : Nat) :
    (standardWild k ^ n) (closedY k) = closedY k := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pow_succ']
      change standardWild k ((standardWild k ^ n) (closedY k)) = closedY k
      rw [ih, (standard_wild_coordinates k).2.1]

theorem standard_wild_power_constant (n : Nat) (a : k) :
    (standardWild k ^ n) (closedConstants k a) = closedConstants k a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pow_succ']
      change standardWild k ((standardWild k ^ n) (closedConstants k a)) =
        closedConstants k a
      rw [ih, (standard_wild_coordinates k).2.2]

theorem standard_wild_open_power_coe (n : Nat) (z : closedOpen k) :
    (((standardWildOpen k ^ n) z : closedOpen k) : ClosedFunctionField k) =
      (standardWild k ^ n) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pow_succ']
      change standardWild k
        (((standardWildOpen k ^ n) z : closedOpen k) : ClosedFunctionField k) =
          standardWild k ((standardWild k ^ n) z)
      exact congrArg (standardWild k) ih

private theorem pull_shift_closed_coordinates (j : ZMod 5) :
    pullShift (0 : k) j (fibreX (0 : k)) =
      fibreX (0 : k) + constantMap (0 : k) (-ZMod.castHom (dvd_refl 5) k j) ∧
    pullShift (0 : k) j (fibreY (0 : k)) = fibreY (0 : k) ∧
    ∀ a : k, pullShift (0 : k) j (constantMap (0 : k) a) = constantMap (0 : k) a := by
  unfold pullShift
  exact wildShift_coordinates _ _ _

/-- The power of the actual open translation extends the original affine pullback. -/
theorem closed_wild_intertwines (j : ZMod 5) :
    (standardWildOpen k ^ j.val).toRingHom.comp (closedCurveMap k) =
      (closedCurveMap k).comp (pullShift (0 : k) j) := by
  have scalar :
      closedConstants k (ZMod.castHom (dvd_refl 5) k j) =
        (j.val : ClosedFunctionField k) := by
    change closedConstants k (ZMod.cast j) = _
    rw [← ZMod.natCast_val, map_natCast]
  have field_identity :
      (standardWild k ^ j.val).toRingHom.comp
        (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)) =
      (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)).comp
        (pullShift (0 : k) j) := by
    apply double_cover_hom_ext (branchPolynomial (0 : k))
    · intro a
      change (standardWild k ^ j.val) (closedConstants k a) =
        algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
          (pullShift (0 : k) j (constantMap (0 : k) a))
      rw [standard_wild_power_constant, (pull_shift_closed_coordinates k j).2.2]
      rfl
    · change (standardWild k ^ j.val) (closedX k) =
        algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
          (pullShift (0 : k) j (fibreX (0 : k)))
      rw [standard_wild_power_x, (pull_shift_closed_coordinates k j).1, map_add]
      change closedX k - (j.val : ClosedFunctionField k) =
        closedX k + closedConstants k (-ZMod.castHom (dvd_refl 5) k j)
      rw [map_neg, scalar]
      ring
    · change (standardWild k ^ j.val) (closedY k) =
        algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)
          (pullShift (0 : k) j (fibreY (0 : k)))
      rw [standard_wild_power_y, (pull_shift_closed_coordinates k j).2.1]
      rfl
  apply RingHom.ext
  intro z
  apply Subtype.ext
  change (((standardWildOpen k ^ j.val) (closedCurveMap k z) : closedOpen k) :
      ClosedFunctionField k) =
    algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) (pullShift (0 : k) j z)
  rw [standard_wild_open_power_coe]
  exact RingHom.congr_fun field_identity z

variable [IsAlgClosed k]

/-- The five-translate norm is one for every class on the actual common open. -/
theorem standard_open_class_norm (D : ClassGroup (closedOpen k)) :
    (∏ j : ZMod 5, classEquiv (standardWildOpen k ^ j.val) D) = 1 := by
  haveI := geometric_curve_dedekind (0 : k)
  have norm (C : ClassGroup (CurveRing (0 : k))) :
      (∏ j : ZMod 5, classEnd (pullShift (0 : k) j)
        (pullShift_injective (0 : k) j) C) = 1 := by
    simpa only [wildClassShift] using wild_class_norm (0 : k) C
  simpa only [classEquiv_apply] using class_norm_descends
    (closedCurveMap k) (closed_curve_map_injective k)
    (closed_class_extension_surjective k)
    (pullShift (0 : k)) (pullShift_injective (0 : k))
    (fun j : ZMod 5 => (standardWildOpen k ^ j.val).toRingHom)
    (fun j => (standardWildOpen k ^ j.val).injective)
    (closed_wild_intertwines k) norm D

theorem conjugated_wild_open_power (n : Nat) :
    conjugatedWildOpen k ^ n =
      closedInversion k * standardWildOpen k ^ n * (closedInversion k)⁻¹ := by
  change (closedInversion k * standardWildOpen k * (closedInversion k)⁻¹) ^ n = _
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      group

/-- The norm identity holds for the genuine reciprocal-coordinate wild action. -/
theorem conjugated_open_class_norm (D : ClassGroup (closedOpen k)) :
    (∏ j : ZMod 5, classEquiv (conjugatedWildOpen k ^ j.val) D) = 1 := by
  simp_rw [conjugated_wild_open_power]
  exact class_norm_conjugates (closedInversion k)
    (fun j : ZMod 5 => standardWildOpen k ^ j.val) (standard_open_class_norm k) D

#print axioms standard_wild_power_x
#print axioms standard_wild_power_y
#print axioms standard_wild_power_constant
#print axioms standard_wild_open_power_coe
#print axioms closed_wild_intertwines
#print axioms standard_open_class_norm
#print axioms conjugated_wild_open_power
#print axioms conjugated_open_class_norm

end
end BealCM.FiveFibre.CommonOpen

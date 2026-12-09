import FiveClosedOpenReversal
import FiveHyperellipticClasses

open scoped BigOperators

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5]

theorem closed_tame_intertwines (i : k) (square : i ^ 2 = -1) :
    (standardTameOpen k i square).toRingHom.comp (closedCurveMap k) =
      (closedCurveMap k).comp (tameReflect (0 : k) 0 i (by ring) square) := by
  apply RingHom.ext
  intro z
  apply Subtype.ext
  exact standard_tame_integral k i square z

variable [IsAlgClosed k]

/-- The square of the actual tame action is inversion on every common-open class. -/
theorem standard_open_tame_square (i : k) (square : i ^ 2 = -1)
    (D : ClassGroup (closedOpen k)) :
    classEquiv (standardTameOpen k i square)
      (classEquiv (standardTameOpen k i square) D) = D⁻¹ := by
  haveI := geometric_curve_dedekind (0 : k)
  obtain ⟨C, rfl⟩ := closed_class_extension_surjective k D
  let affineAction := tameReflect (0 : k) 0 i (by ring) square
  have affineInjective : Function.Injective affineAction :=
    tameReflect_injective (0 : k) 0 i (by ring) square
  have commute (E : ClassGroup (CurveRing (0 : k))) :
      classEquiv (standardTameOpen k i square)
        (classMap (closedCurveMap k) (closed_curve_map_injective k) E) =
      classMap (closedCurveMap k) (closed_curve_map_injective k)
        (classEnd affineAction affineInjective E) := by
    exact classMap_intertwines (closedCurveMap k) (closed_curve_map_injective k)
      affineAction affineInjective (standardTameOpen k i square).toRingHom
      (standardTameOpen k i square).injective (closed_tame_intertwines k i square) E
  rw [commute, commute]
  have affine_square :
      classEnd affineAction affineInjective (classEnd affineAction affineInjective C) =
        C⁻¹ :=
    tame_square_class_inverse (0 : k) 0 i (by ring) square C
  rw [affine_square, map_inv]

/-- Reciprocal-chart conjugation preserves the tame-square inversion identity. -/
theorem conjugated_open_tame_square (i : k) (square : i ^ 2 = -1)
    (D : ClassGroup (closedOpen k)) :
    classEquiv (conjugatedTameOpen k i square)
      (classEquiv (conjugatedTameOpen k i square) D) = D⁻¹ := by
  have cancel (E : ClassGroup (closedOpen k)) :
      classEquiv ((closedInversion k)⁻¹) (classEquiv (closedInversion k) E) = E := by
    rw [← classEquiv_mul, inv_mul_cancel, classEquiv_identity]
  change classEquiv
      (closedInversion k * standardTameOpen k i square * (closedInversion k)⁻¹)
      (classEquiv
        (closedInversion k * standardTameOpen k i square * (closedInversion k)⁻¹) D) =
    D⁻¹
  simp only [classEquiv_mul]
  rw [cancel, standard_open_tame_square, map_inv]
  rw [← classEquiv_mul, mul_inv_cancel, classEquiv_identity]

/-- All three inertia identities hold on the same genuine common-open class group. -/
theorem conjugated_open_inertia_relations (i : k) (square : i ^ 2 = -1)
    (D : ClassGroup (closedOpen k)) :
    (∏ j : ZMod 5, classEquiv (conjugatedWildOpen k ^ j.val) D) = 1 ∧
    classEquiv (conjugatedWildOpen k)
      (classEquiv (conjugatedTameOpen k i square)
        (classEquiv (conjugatedWildOpen k) D)) =
      classEquiv (conjugatedTameOpen k i square) D ∧
    classEquiv (conjugatedTameOpen k i square)
      (classEquiv (conjugatedTameOpen k i square) D) = D⁻¹ :=
  ⟨conjugated_open_class_norm k D, conjugated_open_class_reverse k i square D,
    conjugated_open_tame_square k i square D⟩

#print axioms closed_tame_intertwines
#print axioms standard_open_tame_square
#print axioms conjugated_open_tame_square
#print axioms conjugated_open_inertia_relations

end
end BealCM.FiveFibre.CommonOpen

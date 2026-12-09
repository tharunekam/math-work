import FiveClosedOpenNorm

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5]

theorem standard_field_reverse (i : k) (square : i ^ 2 = -1) :
    standardWild k * standardTame k i square * standardWild k =
      standardTame k i square := by
  have equality :
      (standardWild k * standardTame k i square * standardWild k).toRingHom =
        (standardTame k i square).toRingHom := by
    apply closed_field_hom_ext k
    · intro a
      change standardWild k (standardTame k i square
        (standardWild k (closedConstants k a))) =
          standardTame k i square (closedConstants k a)
      simp only [(standard_wild_coordinates k).2.2,
        (standard_tame_coordinates k i square).2.2]
    · change standardWild k (standardTame k i square (standardWild k (closedX k))) =
        standardTame k i square (closedX k)
      rw [(standard_wild_coordinates k).1, map_sub,
        (standard_tame_coordinates k i square).1, map_one, map_sub, map_neg,
        (standard_wild_coordinates k).1, map_one]
      ring
    · change standardWild k (standardTame k i square (standardWild k (closedY k))) =
        standardTame k i square (closedY k)
      simp only [(standard_wild_coordinates k).2.1,
        (standard_tame_coordinates k i square).2.1, map_mul,
        (standard_wild_coordinates k).2.2]
  apply RingEquiv.ext
  intro z
  exact RingHom.congr_fun equality z

theorem standard_open_reverse (i : k) (square : i ^ 2 = -1) :
    standardWildOpen k * standardTameOpen k i square * standardWildOpen k =
      standardTameOpen k i square := by
  apply RingEquiv.ext
  intro z
  apply Subtype.ext
  change standardWild k (standardTame k i square (standardWild k (z : ClosedFunctionField k))) =
    standardTame k i square (z : ClosedFunctionField k)
  exact congrArg (fun action : ClosedFunctionField k ≃+* ClosedFunctionField k =>
    action (z : ClosedFunctionField k)) (standard_field_reverse k i square)

/-- The tame action reverses the wild action on the genuine common-open ring. -/
theorem conjugated_open_reverse (i : k) (square : i ^ 2 = -1) :
    conjugatedWildOpen k * conjugatedTameOpen k i square * conjugatedWildOpen k =
      conjugatedTameOpen k i square := by
  change (closedInversion k * standardWildOpen k * (closedInversion k)⁻¹) *
      (closedInversion k * standardTameOpen k i square * (closedInversion k)⁻¹) *
      (closedInversion k * standardWildOpen k * (closedInversion k)⁻¹) =
    closedInversion k * standardTameOpen k i square * (closedInversion k)⁻¹
  calc
    _ = closedInversion k *
        (standardWildOpen k * standardTameOpen k i square * standardWildOpen k) *
        (closedInversion k)⁻¹ := by group
    _ = _ := by rw [standard_open_reverse]

variable [IsAlgClosed k]

/-- The actual induced class-group actions satisfy the same reversal relation. -/
theorem conjugated_open_class_reverse (i : k) (square : i ^ 2 = -1)
    (D : ClassGroup (closedOpen k)) :
    classEquiv (conjugatedWildOpen k)
      (classEquiv (conjugatedTameOpen k i square)
        (classEquiv (conjugatedWildOpen k) D)) =
      classEquiv (conjugatedTameOpen k i square) D := by
  rw [← classEquiv_mul, ← classEquiv_mul, conjugated_open_reverse]

#print axioms standard_field_reverse
#print axioms standard_open_reverse
#print axioms conjugated_open_reverse
#print axioms conjugated_open_class_reverse

end
end BealCM.FiveFibre.CommonOpen

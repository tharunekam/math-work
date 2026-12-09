import FiveClosedInversion
import FiveClosedStandardActions

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k]

theorem inversion_inverse_coordinates :
    (inversion k).symm (closedX k) = -1 / closedX k ∧
    (inversion k).symm (closedY k) = -closedY k / closedX k ^ 3 ∧
    ∀ a : k, (inversion k).symm (closedConstants k a) = closedConstants k a := by
  refine ⟨?_, ?_, ?_⟩
  · change inversionHom k (inversionHom k (inversionHom k (closedX k))) = _
    rw [inversion_hom_square_x, inversion_hom_x]
  · change inversionHom k (inversionHom k (inversionHom k (closedY k))) = _
    rw [inversion_hom_square_y, map_neg, inversion_hom_y]
    simp only [neg_div]
  · intro a
    change inversionHom k (inversionHom k (inversionHom k (closedConstants k a))) = _
    simp only [inversion_hom_constant]

private theorem reciprocal_difference {F : Type*} [Field F] (x : F) (nonzero : x ≠ 0) :
    -1 / x - 1 = -(1 + x) / x := by
  calc
    -1 / x - 1 = -1 / x - x / x := by rw [div_self nonzero]
    _ = (-1 - x) / x := (sub_div (-1) x x).symm
    _ = -(1 + x) / x := by
      congr 1
      ring

variable [CharP k 5]

/-- Conjugate the actual standard wild field action through the reciprocal automorphism. -/
def conjugatedWild : ClosedFunctionField k ≃+* ClosedFunctionField k :=
  ((inversion k).symm.trans (standardWild k)).trans (inversion k)

/-- The same actual conjugation reverses the tame ordinate multiplier. -/
def conjugatedTame (i : k) (square : i ^ 2 = -1) :
    ClosedFunctionField k ≃+* ClosedFunctionField k :=
  ((inversion k).symm.trans (standardTame k i square)).trans (inversion k)

theorem conjugated_wild_coordinates :
    conjugatedWild k (closedX k) = closedX k / (1 + closedX k) ∧
    conjugatedWild k (closedY k) = closedY k / (1 + closedX k) ^ 3 ∧
    ∀ a : k, conjugatedWild k (closedConstants k a) = closedConstants k a := by
  have denominator := reciprocal_difference (closedX k) (closed_x_ne_zero k)
  have denominator_cube :
      (-1 / closedX k - 1) ^ 3 = -(1 + closedX k) ^ 3 / closedX k ^ 3 := by
    rw [denominator, div_pow]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change inversion k (standardWild k ((inversion k).symm (closedX k))) = _
    rw [(inversion_inverse_coordinates k).1, map_div₀, map_neg, map_one,
      (standard_wild_coordinates k).1, map_div₀, map_neg, map_one, map_sub,
      (inversion_coordinates k).1, map_one, denominator, div_div]
    simp
  · change inversion k (standardWild k ((inversion k).symm (closedY k))) = _
    rw [(inversion_inverse_coordinates k).2.1, map_div₀, map_neg,
      (standard_wild_coordinates k).2.1, map_pow, (standard_wild_coordinates k).1,
      map_div₀, map_neg, (inversion_coordinates k).2.1, map_pow, map_sub,
      (inversion_coordinates k).1, map_one, denominator_cube, div_div]
    rw [neg_mul, div_mul_cancel₀ _ (pow_ne_zero 3 (closed_x_ne_zero k))]
    simp
  · intro a
    change inversion k (standardWild k ((inversion k).symm (closedConstants k a))) = _
    rw [(inversion_inverse_coordinates k).2.2,
      (standard_wild_coordinates k).2.2, (inversion_coordinates k).2.2]

theorem conjugated_tame_coordinates (i : k) (square : i ^ 2 = -1) :
    conjugatedTame k i square (closedX k) = -closedX k ∧
    conjugatedTame k i square (closedY k) = -(closedConstants k i) * closedY k ∧
    ∀ a : k, conjugatedTame k i square (closedConstants k a) = closedConstants k a := by
  have intermediate_x :
      standardTame k i square ((inversion k).symm (closedX k)) =
        -(inversion k (closedX k)) := by
    rw [(inversion_inverse_coordinates k).1, map_div₀, map_neg, map_one,
      (standard_tame_coordinates k i square).1, (inversion_coordinates k).1]
    exact (CommonOpenCoordinates.tame_conjugation (closedConstants k i)
      (closedX k) (closedY k) (closed_x_ne_zero k)).1.symm
  have intermediate_y :
      standardTame k i square ((inversion k).symm (closedY k)) =
        closedConstants k i * inversion k (closedY k) := by
    rw [(inversion_inverse_coordinates k).2.1, map_div₀, map_neg,
      (standard_tame_coordinates k i square).2.1, map_pow,
      (standard_tame_coordinates k i square).1, (inversion_coordinates k).2.1]
    simpa only [neg_mul] using
      (CommonOpenCoordinates.tame_conjugation (closedConstants k i)
        (closedX k) (closedY k) (closed_x_ne_zero k)).2.symm
  refine ⟨?_, ?_, ?_⟩
  · change inversion k (standardTame k i square ((inversion k).symm (closedX k))) = _
    rw [intermediate_x, map_neg]
    change -inversionHom k (inversionHom k (closedX k)) = -closedX k
    rw [inversion_hom_square_x]
  · change inversion k (standardTame k i square ((inversion k).symm (closedY k))) = _
    rw [intermediate_y, map_mul, (inversion_coordinates k).2.2]
    change closedConstants k i * inversionHom k (inversionHom k (closedY k)) =
      -(closedConstants k i) * closedY k
    rw [inversion_hom_square_y]
    ring
  · intro a
    change inversion k
      (standardTame k i square ((inversion k).symm (closedConstants k a))) = _
    rw [(inversion_inverse_coordinates k).2.2,
      (standard_tame_coordinates k i square).2.2, (inversion_coordinates k).2.2]

theorem conjugated_wild_order : conjugatedWild k ^ 5 = 1 := by
  change (inversion k * standardWild k * (inversion k)⁻¹) ^ 5 = 1
  calc
    (inversion k * standardWild k * (inversion k)⁻¹) ^ 5 =
        inversion k * (standardWild k ^ 5) * (inversion k)⁻¹ := by group
    _ = 1 := by rw [standard_wild_order, mul_one, mul_inv_cancel]

theorem conjugated_tame_order (i : k) (square : i ^ 2 = -1) :
    conjugatedTame k i square ^ 4 = 1 := by
  change (inversion k * standardTame k i square * (inversion k)⁻¹) ^ 4 = 1
  calc
    (inversion k * standardTame k i square * (inversion k)⁻¹) ^ 4 =
        inversion k * (standardTame k i square ^ 4) * (inversion k)⁻¹ := by group
    _ = 1 := by rw [standard_tame_order, mul_one, mul_inv_cancel]

#print axioms inversion_inverse_coordinates
#print axioms conjugated_wild_coordinates
#print axioms conjugated_tame_coordinates
#print axioms conjugated_wild_order
#print axioms conjugated_tame_order

end
end BealCM.FiveFibre.CommonOpen

import FiveClosedActionRestrictions

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5]

/-- The actual reciprocal wild action satisfies the reduced integral
equations after multiplying by its common-open denominator. -/
theorem conjugated_wild_cleared :
    let c := coefficientMap (closedConstants k) (closedX k) (closedY k)
    let x := abscissa (closedConstants k) (closedX k) (closedY k)
    let y : closedOpen k := ⟨closedY k,
      ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩
    (∀ a, conjugatedWildOpen k (c a) = c a) ∧
      (-1 - x) * conjugatedWildOpen k x = -x ∧
      (-1 - x) ^ 3 * conjugatedWildOpen k y = -y := by
  have pole : 1 + closedX k ≠ 0 := by
    intro zero
    have coordinate : closedX k = -1 := by linear_combination zero
    apply pow_ne_zero 2 (closed_y_ne_zero k)
    rw [closed_equation, coordinate]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    change conjugatedWild k (closedConstants k a) = closedConstants k a
    exact (conjugated_wild_coordinates k).2.2 a
  · apply Subtype.ext
    change (-1 - closedX k) * conjugatedWild k (closedX k) = -closedX k
    rw [(conjugated_wild_coordinates k).1]
    field_simp [pole] <;> ring
  · apply Subtype.ext
    change (-1 - closedX k) ^ 3 * conjugatedWild k (closedY k) = -closedY k
    rw [(conjugated_wild_coordinates k).2.1]
    field_simp [pole] <;> ring

/-- The conjugated tame map with standard parameter -i has reciprocal
ordinate multiplier i. -/
theorem conjugated_tame_cleared (i : k) (square : i ^ 2 = -1) :
    let c := coefficientMap (closedConstants k) (closedX k) (closedY k)
    let x := abscissa (closedConstants k) (closedX k) (closedY k)
    let y : closedOpen k := ⟨closedY k,
      ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩
    let ψ := conjugatedTameOpen k (-i) (by simpa only [neg_sq] using square)
    (∀ a, ψ (c a) = c a) ∧
      (-1 : closedOpen k) * ψ x = x ∧
      (-1 : closedOpen k) ^ 3 * ψ y = -(c i) * y := by
  have negative_square : (-i) ^ 2 = -1 := by simpa only [neg_sq] using square
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    change conjugatedTame k (-i) negative_square (closedConstants k a) = closedConstants k a
    exact (conjugated_tame_coordinates k (-i) negative_square).2.2 a
  · apply Subtype.ext
    change (-1 : ClosedFunctionField k) *
      conjugatedTame k (-i) negative_square (closedX k) = closedX k
    rw [(conjugated_tame_coordinates k (-i) negative_square).1]
    ring
  · apply Subtype.ext
    change (-1 : ClosedFunctionField k) ^ 3 *
      conjugatedTame k (-i) negative_square (closedY k) =
        -(closedConstants k i) * closedY k
    rw [(conjugated_tame_coordinates k (-i) negative_square).2.1, map_neg]
    ring

#print axioms conjugated_wild_cleared
#print axioms conjugated_tame_cleared
end
end BealCM.FiveFibre.CommonOpen

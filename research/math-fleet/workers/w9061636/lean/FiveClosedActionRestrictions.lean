import FiveClosedInversionOpen
import FiveClosedConjugation

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k]

private theorem stable_of_closed_generators
    (action : ClosedFunctionField k ≃+* ClosedFunctionField k)
    (coefficients : ∀ a : k, action (closedConstants k a) = closedConstants k a)
    (abscissa : action (closedX k) ∈ closedOpen k)
    (ordinate : action (closedY k) ∈ closedOpen k)
    (inverse_ordinate : action ((closedY k)⁻¹) ∈ closedOpen k) :
    ∀ z ∈ closedOpen k, action z ∈ closedOpen k := by
  change closedOpen k ≤ (closedOpen k).comap action.toRingHom
  apply Subring.closure_le.mpr
  intro z member
  change action z ∈ closedOpen k
  rcases member with constant | coordinate
  · obtain ⟨a, rfl⟩ := constant
    rw [coefficients]
    exact constant_mem (closedConstants k) (closedX k) (closedY k) a
  · have coordinate_cases :
        z = closedX k ∨ z = closedY k ∨ z = (closedY k)⁻¹ := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using coordinate
    rcases coordinate_cases with rfl | rfl | rfl
    · exact abscissa
    · exact ordinate
    · exact inverse_ordinate

variable [CharP k 5]

theorem standard_wild_preserves_closed_open :
    ∀ z ∈ closedOpen k, standardWild k z ∈ closedOpen k := by
  apply stable_of_closed_generators k (standardWild k)
    (standard_wild_coordinates k).2.2
  · rw [(standard_wild_coordinates k).1]
    exact (closedOpen k).sub_mem
      (abscissa_mem (closedConstants k) (closedX k) (closedY k)) (closedOpen k).one_mem
  · rw [(standard_wild_coordinates k).2.1]
    exact ordinate_mem (closedConstants k) (closedX k) (closedY k)
  · rw [map_inv₀, (standard_wild_coordinates k).2.1]
    exact inverse_ordinate_mem (closedConstants k) (closedX k) (closedY k)

theorem standard_tame_preserves_closed_open (i : k) (square : i ^ 2 = -1) :
    ∀ z ∈ closedOpen k, standardTame k i square z ∈ closedOpen k := by
  apply stable_of_closed_generators k (standardTame k i square)
    (standard_tame_coordinates k i square).2.2
  · rw [(standard_tame_coordinates k i square).1]
    exact (closedOpen k).neg_mem
      (abscissa_mem (closedConstants k) (closedX k) (closedY k))
  · rw [(standard_tame_coordinates k i square).2.1]
    exact (closedOpen k).mul_mem
      (constant_mem (closedConstants k) (closedX k) (closedY k) i)
      (ordinate_mem (closedConstants k) (closedX k) (closedY k))
  · rw [map_inv₀, (standard_tame_coordinates k i square).2.1, mul_inv_rev]
    have inverse_constant : (closedConstants k i)⁻¹ ∈ closedOpen k := by
      rw [← map_inv₀]
      exact constant_mem (closedConstants k) (closedX k) (closedY k) i⁻¹
    exact (closedOpen k).mul_mem
      (inverse_ordinate_mem (closedConstants k) (closedX k) (closedY k)) inverse_constant

def standardWildOpen : closedOpen k ≃+* closedOpen k :=
  restrictAction (closedOpen k) (standardWild k) (standard_wild_preserves_closed_open k)
    5 (by decide) (by
      intro z
      change (standardWild k ^ 5) z = z
      exact congrArg (fun action : ClosedFunctionField k ≃+* ClosedFunctionField k =>
        action z) (standard_wild_order k))

def standardTameOpen (i : k) (square : i ^ 2 = -1) : closedOpen k ≃+* closedOpen k :=
  restrictAction (closedOpen k) (standardTame k i square)
    (standard_tame_preserves_closed_open k i square) 4 (by decide) (by
      intro z
      change (standardTame k i square ^ 4) z = z
      exact congrArg (fun action : ClosedFunctionField k ≃+* ClosedFunctionField k =>
        action z) (standard_tame_order k i square))

def conjugatedWildOpen : closedOpen k ≃+* closedOpen k :=
  ((closedInversion k).symm.trans (standardWildOpen k)).trans (closedInversion k)

def conjugatedTameOpen (i : k) (square : i ^ 2 = -1) : closedOpen k ≃+* closedOpen k :=
  ((closedInversion k).symm.trans (standardTameOpen k i square)).trans (closedInversion k)

theorem conjugated_wild_open_coe (z : closedOpen k) :
    ((conjugatedWildOpen k z : closedOpen k) : ClosedFunctionField k) =
      conjugatedWild k z := rfl

theorem conjugated_tame_open_coe (i : k) (square : i ^ 2 = -1) (z : closedOpen k) :
    ((conjugatedTameOpen k i square z : closedOpen k) : ClosedFunctionField k) =
      conjugatedTame k i square z := rfl

theorem conjugated_wild_open_order : conjugatedWildOpen k ^ 5 = 1 := by
  apply RingEquiv.ext
  intro z
  apply Subtype.ext
  change (conjugatedWild k ^ 5) (z : ClosedFunctionField k) = z
  exact congrArg (fun action : ClosedFunctionField k ≃+* ClosedFunctionField k =>
    action z) (conjugated_wild_order k)

theorem conjugated_tame_open_order (i : k) (square : i ^ 2 = -1) :
    conjugatedTameOpen k i square ^ 4 = 1 := by
  apply RingEquiv.ext
  intro z
  apply Subtype.ext
  change (conjugatedTame k i square ^ 4) (z : ClosedFunctionField k) = z
  exact congrArg (fun action : ClosedFunctionField k ≃+* ClosedFunctionField k =>
    action z) (conjugated_tame_order k i square)

#print axioms standard_wild_preserves_closed_open
#print axioms standard_tame_preserves_closed_open
#print axioms conjugated_wild_open_coe
#print axioms conjugated_tame_open_coe
#print axioms conjugated_wild_open_order
#print axioms conjugated_tame_open_order

end
end BealCM.FiveFibre.CommonOpen

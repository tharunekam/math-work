import FivePhysicalFamilies
import SingleChamberExchange

/-! Any integrally surjective collection on the nine-point board containing
a certified fifth-index basis contains a unit physical selection. -/
namespace W112.FiveFamilySelection

open W112.FivePhysicalFamilies W112.SingleChamberExchange

def familyMatrix {C : Type*} (p : Pattern) (faces : C → Finset (Fin 9)) : Matrix Index C ℤ :=
  fun i j => column p (faces j) i

theorem unit_from_five_family {C : Type*} [Fintype C] (p : Pattern)
    (faces : C → Finset (Fin 9)) (size : ∀ t, (faces t).card = 5) (k : Index ↪ C)
    (seed : ∀ j, faces (k j) = chambers p j)
    (onto : Function.Surjective (familyMatrix p faces).mulVec) :
    ∃ u : Index ↪ C, IsUnit (((familyMatrix p faces).submatrix id u).det) := by
  let A := familyMatrix p faces
  have base : A.submatrix id k = physical p := by
    ext i j
    exact congrArg (fun t => column p t i) (seed j)
  have fifth := determinant_five p
  apply exchange_from_determinants A onto k
  · rw [base]
    omega
  · rw [base]
    intro unit
    have signs := Int.isUnit_eq_one_or unit
    omega
  · intro c
    rw [base]
    obtain divides | units := all_physical_replacements p (faces c) (size c)
    · left
      intro j
      rcases fifth with hp | hm
      · rw [hp]
        exact divides j
      · rw [hm]
        exact neg_dvd.mpr (divides j)
    · right
      obtain ⟨j, hj⟩ := units
      refine ⟨j, ?_⟩
      change IsUnit (((physical p).updateCol j (column p (faces c))).det)
      rcases hj with h | h <;> simp [h]

end W112.FiveFamilySelection

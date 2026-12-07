import QuadAbstract
import QuadOrientationTable

namespace Erdos132.QuadraticPalette.Orientation
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)

def entry (i : ℕ) : K := withZero[i]?.getD 0

theorem index_for {e : K} (h : e∈palette) :
    ∃ j∈([1,2,3,4,5]:List ℕ), entry j=e := by
  simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨1,by decide,rfl⟩ | exact ⟨2,by decide,rfl⟩ |
            exact ⟨3,by decide,rfl⟩ | exact ⟨4,by decide,rfl⟩ |
            exact ⟨5,by decide,rfl⟩

theorem gate_budget (i j k : ℕ) (line : Bool) (ok : gate i j k line=true) :
    (Frame.mk (entry i) (entry j) (entry k) line).Budget := by
  let f := Frame.mk (entry i) (entry j) (entry k) line
  intro nz C inc cl
  have pass : verify f f.pool (table i j k line)=true := by
    change (if f.den=0 then true else verify f f.pool (table i j k line))=true at ok
    simpa only [if_neg nz] using ok
  obtain ⟨owner,covered⟩ := verified_orientation f _ _ C pass inc cl
  exact oriented_card C f.hit f.hit_symm owner covered

theorem target_by_orientation (i : ℕ) (hi : i∈([1,4]:List ℕ)) : TargetBudget (entry i) := by
  obtain ⟨one,two⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp all_verified i hi)
  refine ⟨gate_budget i 0 i true one,?_⟩
  intro e he m hm
  obtain ⟨j,hj,rfl⟩ := index_for he
  obtain ⟨k,hk,rfl⟩ := index_for hm
  exact gate_budget i j k false (List.all_eq_true.mp (List.all_eq_true.mp two j hj) k hk)

/-- This obtains exactly the same physical pairMultiplicity endpoint using
the 66 explicit one-outgoing-edge orientations and no recursive clique census. -/
theorem physical (A : Finset Plane)
    (values : ∀ x∈A, ∀ y∈A, x≠y →
      2*(dist x y)^2∈([2-Real.sqrt 3,1,2,2+Real.sqrt 3,6] : List ℝ)) :
    pairMultiplicity A (Real.sqrt ((2-Real.sqrt 3)/2)) ≤ A.card ∧
    pairMultiplicity A (Real.sqrt ((2+Real.sqrt 3)/2)) ≤ A.card :=
  extremes_with A (target_by_orientation 1 (by decide))
    (target_by_orientation 4 (by decide)) values

#print axioms target_by_orientation
#print axioms physical
end Erdos132.QuadraticPalette.Orientation

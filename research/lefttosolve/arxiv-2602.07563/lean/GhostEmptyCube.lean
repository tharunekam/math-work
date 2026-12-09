import GhostVolume

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostEmptyCube

open WastlundGhostVolume

/-- Zero coordinates give a single configuration, independently of the cutoff. -/
theorem emptyCubeIntegral {J : Type*} [Fintype J] [IsEmpty J] (B : ℝ)
    (F : (J → ℝ) → ℂ) :
    (∫ x in cube J B, F x) = F (fun j => isEmptyElim j) := by
  classical
  let v : J → ℝ := fun j => isEmptyElim j
  have he : cube J B = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  rw [he, Measure.restrict_univ]
  have hμ : (volume : Measure (J → ℝ)) = Measure.dirac v :=
    Measure.volume_pi_eq_dirac v
  rw [hμ, integral_dirac]

/-- At degree zero the full sum of stratum volumes is exactly the value on
the ordinary board. There are no geometric or rate prefactors. -/
theorem degreeZero {ι : Type*} [Fintype ι] (B : ℝ)
    (F : (S : Finset ι) → (S → ℝ) → ℂ) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard 0, ∫ x in cube S B, F S x) =
      F ∅ (fun i => False.elim (Finset.notMem_empty i.val i.property)) := by
  classical
  simpa only [Finset.powersetCard_zero, Finset.sum_singleton] using
    (emptyCubeIntegral (J := (↑(∅ : Finset ι))) B (F ∅)).trans
      (congrArg (F ∅) (Subsingleton.elim _ _))

end WastlundGhostEmptyCube

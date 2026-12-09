import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic

namespace BealCM

/-- Finite free modules over an adically complete ring are complete. The comparison
maps are the canonical coordinatewise completion maps. -/
theorem complete_of_coordinate_basis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I R] {n : ℕ} (B : Module.Basis (Fin n) R M) :
    IsAdicComplete I M := by
  let e := B.equivFun
  let p := (AdicCompletion.congr I e).toEquiv.trans (AdicCompletion.piEquivFin I n).toEquiv
  have natural (x : M) (i : Fin n) :
      p (AdicCompletion.of I M x) i = AdicCompletion.of I R (e x i) := by
    change (AdicCompletion.piEquivFin I n ((AdicCompletion.congr I e)
      (AdicCompletion.of I M x))) i = _
    rw [AdicCompletion.piEquivFin_apply, AdicCompletion.congr_apply, AdicCompletion.map_of]
    rfl
  apply AdicCompletion.of_bijective_iff.mp
  constructor
  · intro x y h
    apply e.injective
    funext i
    apply (AdicCompletion.of_bijective I R).1
    rw [← natural,← natural,h]
  · intro x
    choose coords hcoords using fun i : Fin n => (AdicCompletion.of_bijective I R).2 (p x i)
    refine ⟨e.symm coords,p.injective ?_⟩
    funext i
    rw [natural]
    simpa using hcoords i

#print axioms complete_of_coordinate_basis
end BealCM

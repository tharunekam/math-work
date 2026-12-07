import ElevenSixResiduals
import ExceptionalSix5359
import ExceptionalSix5364
import ExceptionalSix5370
import ExceptionalSix5373
import ExceptionalSix5401
import ExceptionalSix5420
import ExceptionalSix5428
import ExceptionalSix5445
import ExceptionalSix5450
import ExceptionalSix5453
import ExceptionalSix5469

namespace Erdos132.ElevenPoints
open Erdos132.PlanarGram (Plane)
open Erdos132.Coverage.Catalogue (Id)
open Erdos132.FieldTables.CatalogueWord (Listed Residual)
open OMA.S_erdos_132 (rareDistances)

/-- Every eleven-point subset of the Euclidean plane determines at least
two distinct positive distances which each occur in at most eleven unordered pairs. -/
theorem two_rare (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card := by
  refine Erdos132.ElevenMaximalRoot.two_rare_of_six_site_residuals ?_ A size
  intro j listed residual
  by_cases h5359 : j.val=5359
  · have fixed : j=(⟨5359,by decide⟩ : Id) := Fin.ext h5359
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5359
  by_cases h5364 : j.val=5364
  · have fixed : j=(⟨5364,by decide⟩ : Id) := Fin.ext h5364
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5364
  by_cases h5370 : j.val=5370
  · have fixed : j=(⟨5370,by decide⟩ : Id) := Fin.ext h5370
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5370
  by_cases h5373 : j.val=5373
  · have fixed : j=(⟨5373,by decide⟩ : Id) := Fin.ext h5373
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5373
  by_cases h5401 : j.val=5401
  · have fixed : j=(⟨5401,by decide⟩ : Id) := Fin.ext h5401
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5401
  by_cases h5420 : j.val=5420
  · have fixed : j=(⟨5420,by decide⟩ : Id) := Fin.ext h5420
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5420
  by_cases h5428 : j.val=5428
  · have fixed : j=(⟨5428,by decide⟩ : Id) := Fin.ext h5428
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5428
  by_cases h5445 : j.val=5445
  · have fixed : j=(⟨5445,by decide⟩ : Id) := Fin.ext h5445
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5445
  by_cases h5450 : j.val=5450
  · have fixed : j=(⟨5450,by decide⟩ : Id) := Fin.ext h5450
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5450
  by_cases h5453 : j.val=5453
  · have fixed : j=(⟨5453,by decide⟩ : Id) := Fin.ext h5453
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5453
  by_cases h5469 : j.val=5469
  · have fixed : j=(⟨5469,by decide⟩ : Id) := Fin.ext h5469
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5469
  unfold Listed at listed
  simp only [Residual,List.mem_cons,List.not_mem_nil,or_false] at residual
  omega

end Erdos132.ElevenPoints
#print axioms Erdos132.ElevenPoints.two_rare

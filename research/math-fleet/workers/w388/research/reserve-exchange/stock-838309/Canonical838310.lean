import FormalConjectures.ErdosProblems.«687»
import PrimeCover838310

namespace W388BitNumerical838310

/-- Transport the checked simultaneous prime-class cover to the registered supremum. -/
theorem registered_lower_bound : 838309 ≤ Erdos687.Y 128959 := by
  obtain ⟨b,covered⟩ := prime_class_cover
  have member : Green46.IsCoveredByResidues 128959 838309 := by
    refine ⟨b,fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,bound,prime,hit⟩ := covered n lo hi
    exact ⟨p,bound,Nat.prime_def_lt'.mpr prime,hit⟩
  exact le_csSup (s := {y : ℕ | Green46.IsCoveredByResidues 128959 y})
    ⟨primorial 128959, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ member

end W388BitNumerical838310
#print axioms W388BitNumerical838310.registered_lower_bound

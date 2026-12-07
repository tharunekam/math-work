import FormalConjectures.ErdosProblems.«687»
import Cover810047

namespace W388Extension

/-- Transport the checked simultaneous prime-class cover to the registered supremum. -/
theorem registered_lower_bound : 810047 ≤ Erdos687.Y 128257 := by
  obtain ⟨b,covered⟩ := prime_class_cover
  have member : Green46.IsCoveredByResidues 128257 810047 := by
    refine ⟨b,fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,bound,prime,hit⟩ := covered n lo hi
    exact ⟨p,bound,Nat.prime_def_lt'.mpr prime,hit⟩
  exact le_csSup (s := {y : ℕ | Green46.IsCoveredByResidues 128257 y})
    ⟨primorial 128257, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ member

end W388Extension
#print axioms W388Extension.registered_lower_bound

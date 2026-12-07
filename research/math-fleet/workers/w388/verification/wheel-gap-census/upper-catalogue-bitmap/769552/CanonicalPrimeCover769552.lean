import FormalConjectures.ErdosProblems.«687»
import PrimeCover769552

namespace W388BitNumerical769552

/-- Transport the checked simultaneous prime-class cover to the registered supremum. -/
theorem registered_lower_bound : 769551 ≤ Erdos687.Y 105533 := by
  obtain ⟨b,covered⟩ := prime_class_cover
  have member : Green46.IsCoveredByResidues 105533 769551 := by
    refine ⟨b,fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,bound,prime,hit⟩ := covered n lo hi
    exact ⟨p,bound,Nat.prime_def_lt'.mpr prime,hit⟩
  exact le_csSup (s := {y : ℕ | Green46.IsCoveredByResidues 105533 y})
    ⟨primorial 105533, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ member

end W388BitNumerical769552
#print axioms W388BitNumerical769552.registered_lower_bound

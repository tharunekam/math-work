import CanonicalErdos159R2
import C4HighDegreeNormalization
import C4RamseyLowerBound

/-! Equivalences between the canonical degree cases and the original Ramsey statement. -/

namespace Erdos159CanonicalNormalization

open Erdos159DegreeNormalization

/-- Either quantitative degree case suffices for the exact registered Ramsey conclusion. -/
theorem root_of_canonical_low (h : OMA.R_Erdos159_erdos_159_R2.H1) :
    type_of% @Erdos159.erdos_159 :=
  OMA.R_Erdos159_erdos_159_R2.main h (high_degree_of_low_degree h)

theorem root_of_canonical_high (h : OMA.R_Erdos159_erdos_159_R2.H2) :
    type_of% @Erdos159.erdos_159 :=
  OMA.R_Erdos159_erdos_159_R2.main (low_degree_of_high_degree h) h

theorem canonical_degree_cases_iff :
    OMA.R_Erdos159_erdos_159_R2.H1 ↔ OMA.R_Erdos159_erdos_159_R2.H2 :=
  low_degree_iff_high_degree

/-- The registered low-degree case is equivalent to the exact Ramsey statement. -/
theorem canonical_low_iff_root :
    OMA.R_Erdos159_erdos_159_R2.H1 ↔ (type_of% @Erdos159.erdos_159) := by
  refine ⟨root_of_canonical_low, ?_⟩
  intro h
  obtain ⟨ε, A, hε, hA, hb⟩ := uniform_of_erdos159 h
  exact ⟨ε, A, hε, hA, fun n m G hn h4 h3 hi _ => hb n m G hn h4 h3 hi⟩

/-- The registered high-degree case is equivalent to the exact Ramsey statement. -/
theorem canonical_high_iff_root :
    OMA.R_Erdos159_erdos_159_R2.H2 ↔ (type_of% @Erdos159.erdos_159) :=
  canonical_degree_cases_iff.symm.trans canonical_low_iff_root

end Erdos159CanonicalNormalization

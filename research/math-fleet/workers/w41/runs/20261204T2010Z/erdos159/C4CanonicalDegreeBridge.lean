import CanonicalErdos159R2
import C4HighDegreeNormalization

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

end Erdos159CanonicalNormalization

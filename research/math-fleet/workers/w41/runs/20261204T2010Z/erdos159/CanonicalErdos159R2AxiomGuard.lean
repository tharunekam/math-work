import CanonicalErdos159R2

/-! Signature and axiom checks for CanonicalErdos159R2. -/

example : OMA.R_Erdos159_erdos_159_R2.H1 →
    OMA.R_Erdos159_erdos_159_R2.H2 → type_of% @Erdos159.erdos_159 :=
  OMA.R_Erdos159_erdos_159_R2.main

#print axioms OMA.R_Erdos159_erdos_159_R2.main

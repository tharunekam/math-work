import LowerTwentyOne

/-! The exact original registered H4 equivalence after discharging the finite 102-cell certificate. -/

namespace Green17Cardinality

theorem twenty_one_before_277 (r : Fin 278 → Bool)
    (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) :
    21 ≤ (localRed r 0 277).card :=
  twenty_one_before_277_from Green17Lower102.eight_in_102 r hr hb

theorem twenty_one (r : Fin 278 → Bool)
    (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) : 21 ≤ (redPoints r).card :=
  twenty_one_from Green17Lower102.eight_in_102 r hr hb

end Green17Cardinality

namespace Green17Dyadic

theorem h4_iff_twenty_one : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithTwentyOne :=
  h4_iff_twenty_one_from Green17Lower102.eight_in_102

#print axioms h4_iff_twenty_one
end Green17Dyadic

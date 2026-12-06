import Canonical24FromEven
import Final24

/-! Exclude an original sparse parity and transfer its red-count floor to H4. -/
namespace Green17Dyadic

theorem even_refuted24 : Green17ParityBound.RefutesEvenBelow 12 :=
  fun f m cap => Green17ParityCNF.no_sparse_even f m (Nat.le_of_lt_succ cap)

theorem original_twenty_four (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    24 ≤ (redPoints r).card :=
  original_twenty_four_from_even even_refuted24 r hr hb

theorem h4_iff_range_24_to_96 :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4With24To96 :=
  h4_iff_24_to_96_from_even even_refuted24

#print axioms even_refuted24
#print axioms original_twenty_four
#print axioms h4_iff_range_24_to_96
end Green17Dyadic

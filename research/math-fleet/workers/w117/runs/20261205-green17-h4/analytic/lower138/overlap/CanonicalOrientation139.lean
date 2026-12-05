import BothOrientation139
import H4Boundary139
import H4Range96

/-! The exact original cardinality range conditional on one explicit 102-cell oriented inequality. -/

namespace Green17Dyadic
open Green17Orientation139 Green17Prefix204

theorem original_twenty_two_if_positive (p : PositivePrefix) (r : Fin 278 → Bool)
    (hr : RedFree r) (hb : BlueFree r) : 22≤(redPoints r).card := by
  by_contra h
  have cap := original_count_cap r (by omega)
  have lo := twenty_two_if_positive p (extend139 r) (original139 r hr hb)
  omega

def H4WithOrientation22To96 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    22≤(redPoints r).card → (redPoints r).card≤96 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range22_to_96_if_positive (p : PositivePrefix) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithOrientation22To96 := by
  rw [h4_iff_range_21_to_96]
  constructor
  · intro h r hr hb l u a b t
    exact h r hr hb (by omega) u a b t
  · intro h r hr hb _ u a b t
    exact h r hr hb (original_twenty_two_if_positive p r hr hb) u a b t

#print axioms original_twenty_two_if_positive
#print axioms h4_iff_range22_to_96_if_positive
end Green17Dyadic

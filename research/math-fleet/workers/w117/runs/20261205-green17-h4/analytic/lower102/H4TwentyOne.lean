import H4Twenty
import LowerTwentyOne

/-! The original registered H4 restricted to the at least twenty-one red points forced before cell 277. -/

namespace Green17Cardinality

theorem twenty_one_before_277 (r : Fin 278 → Bool)
    (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) :
    21 ≤ (localRed r 0 277).card :=
  packet_card r 0 277 21 (by decide) (Green17Lower102.twenty_one r hr hb)

theorem twenty_one (r : Fin 278 → Bool)
    (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) : 21 ≤ (redPoints r).card :=
  Nat.le_trans (twenty_one_before_277 r hr hb) (Finset.card_le_card (Finset.filter_subset _ _))

end Green17Cardinality

namespace Green17Dyadic

def H4WithTwentyOne : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21 ≤ (redPoints r).card → (redPoints r).card ≤ 140 →
    r (Fin.ofNat 278 277) = false → r (Fin.ofNat 278 276) = false →
    (∃ k : Nat, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) → Conclusion r

theorem h4_iff_twenty_one : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithTwentyOne := by
  constructor
  · intro h r hr hb lo hi a b tail
    exact h r hr hb (Nat.le_trans (by decide : 16 ≤ 21) lo) hi a b tail
  · intro h r hr hb _ hi a b tail
    exact h r hr hb (Green17Cardinality.twenty_one r hr hb) hi a b tail

#print axioms h4_iff_twenty_one
end Green17Dyadic

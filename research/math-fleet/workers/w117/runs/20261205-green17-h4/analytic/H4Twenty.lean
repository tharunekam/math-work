import H4Density
import ListToCards

/-! Canonical H4 is equivalent to its restriction to colorings with at least 20 red cells. -/

namespace Green17Dyadic

def H4WithTwenty : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    20 ≤ (redPoints r).card → (redPoints r).card ≤ 140 →
    r (Fin.ofNat 278 277) = false → r (Fin.ofNat 278 276) = false →
    (∃ k : Nat, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) → Conclusion r

theorem h4_iff_twenty : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithTwenty := by
  constructor
  · intro h r hr hb lo hi a b tail
    exact h r hr hb (Nat.le_trans (by decide : 16 ≤ 20) lo) hi a b tail
  · intro h r hr hb _ hi a b tail
    exact h r hr hb (Green17Cardinality.twenty r hr hb) hi a b tail

#print axioms h4_iff_twenty
end Green17Dyadic

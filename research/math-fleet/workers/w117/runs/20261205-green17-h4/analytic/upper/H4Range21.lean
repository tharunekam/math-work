import H4TwentyOne
import H4Range

/-! Original H4 after the independent 21-red lower and 108-red upper bounds. -/

namespace Green17Dyadic

def H4WithRange21To108 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21 ≤ (redPoints r).card → (redPoints r).card ≤ 108 →
    r (Fin.ofNat 278 277) = false → r (Fin.ofNat 278 276) = false →
    (∃ k : Nat, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) → Conclusion r

theorem h4_iff_range_21_to_108 : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange21To108 := by
  constructor
  · intro h r hr hb lo hi a b tail
    exact h r hr hb (Nat.le_trans (by decide : 16 ≤ 21) lo)
      (Nat.le_trans hi (by decide : 108 ≤ 140)) a b tail
  · intro h r hr hb _ _ a b tail
    exact h r hr hb (Green17Cardinality.twenty_one r hr hb) (Green17Cardinality.upper108 r hr a b) a b tail

#print axioms h4_iff_range_21_to_108
end Green17Dyadic

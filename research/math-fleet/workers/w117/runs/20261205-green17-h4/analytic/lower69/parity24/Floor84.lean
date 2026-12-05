import H4Range84

/-! Incorporate an independently established lower bound into the canonical upper-84 interval. -/

namespace Green17Dyadic

def H4WithLowerTo84 (floor : Nat) : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    floor≤(redPoints r).card → (redPoints r).card≤84 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_floor_to_84 (floor : Nat) (hfloor : 21≤floor)
    (lower : ∀ r : Fin 278 → Bool, RedFree r → BlueFree r → floor≤(redPoints r).card) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithLowerTo84 floor := by
  rw [h4_iff_range_21_to_84]
  constructor
  · intro h r a b l u last penult tail
    exact h r a b (Nat.le_trans hfloor l) u last penult tail
  · intro h r a b _ u last penult tail
    exact h r a b (lower r a b) u last penult tail

#print axioms h4_iff_floor_to_84
end Green17Dyadic

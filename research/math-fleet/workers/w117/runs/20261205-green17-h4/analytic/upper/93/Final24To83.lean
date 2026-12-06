import Canonical83
import Canonical24

/-! The original Green17 endpoint assertion under the exact 24-through-83 red count restriction. -/
namespace Green17Dyadic

def H4WithRange24To83 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r → 24≤(redPoints r).card → (redPoints r).card≤83 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range_24_to_83 : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange24To83 := by
  rw [h4_iff_range_21_to_83]
  constructor
  · intro h r hr hb lo hi a b t
    exact h r hr hb (by omega) hi a b t
  · intro h r hr hb _ hi a b t
    exact h r hr hb (original_twenty_four r hr hb) hi a b t

#print axioms h4_iff_range_24_to_83
end Green17Dyadic

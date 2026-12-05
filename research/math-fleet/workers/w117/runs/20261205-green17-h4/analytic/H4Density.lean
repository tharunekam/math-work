import OMAReductions.R_Green14_W_3_17_R1_H1_R1
import Dyadic

/-! Reduction of the exact H4 goal to its strengthened red-count cases. -/

namespace Green17Dyadic

abbrev Conclusion (r : Fin 278 → Bool) :=
  ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
    r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

def H4WithDensity : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    17 ≤ (redPoints r).card → (redPoints r).card ≤ 140 →
    (∀ k : Fin 278, 273 < k.val → r k = true → 18 ≤ (redPoints r).card) →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) →
    Conclusion r

theorem h4_iff_density : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithDensity := by
  constructor
  · intro h r hr hb lo hi _ a b tail
    exact h r hr hb (Nat.le_trans (by decide : 16 ≤ 17) lo) hi a b tail
  · intro h r hr hb _ hi a b tail
    exact h r hr hb (at_least_seventeen r hr hb) hi (eighteen_of_late_red r hr hb) a b tail

#print axioms h4_iff_density
end Green17Dyadic

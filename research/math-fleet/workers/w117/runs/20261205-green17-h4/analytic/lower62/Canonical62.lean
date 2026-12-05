import Affine62
import H4Boundary139
import H4Range84

/-! Every legal 62-term arithmetic progression in the registered H4 coloring has at least four red points. -/
namespace Green17Dyadic
open Green17Prefix204 Green17Tight139

def All62 (r : Fin 278 → Bool) : Prop :=
  ∀ o d : Nat, 0<d → o+61*d<278 → 4≤count (fun i => extend139 r (o+i*d)) 0 62

theorem original_62 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) : All62 r := by
  intro o d dp lim
  exact Green17Three62.original_278 (extend139 r) (original139 r hr hb) o d dp lim

def With62And84 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21≤(redPoints r).card → (redPoints r).card≤84 → All62 r →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range_and_62 : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ With62And84 := by
  rw [h4_iff_range_21_to_84]
  constructor
  · intro h r hr hb lo hi _ last penult tail
    exact h r hr hb lo hi last penult tail
  · intro h r hr hb lo hi last penult tail
    exact h r hr hb lo hi (original_62 r hr hb) last penult tail

#print axioms original_62
#print axioms h4_iff_range_and_62
end Green17Dyadic

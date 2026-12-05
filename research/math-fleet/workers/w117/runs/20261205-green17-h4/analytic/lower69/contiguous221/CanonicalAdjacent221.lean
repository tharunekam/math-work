import SharpAdjacent221
import Canonical231To84

/-! Combine all contiguous and all step-two 69-term windows in the original Green14 statement. -/
namespace Green17Dyadic
open Green17Prefix204

def AllAdjacentWindows69 (f : Nat → Bool) : Prop :=
  ∀ s : Nat, s+68<278 → 5≤count (fun j => f (s+j)) 0 69

theorem original_adjacent_windows69 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    AllAdjacentWindows69 (extend139 r) :=
  Green17Adjacent69.original_five (extend139 r) (original139 r hr hb)

def H4WithAllWindows69 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21≤(redPoints r).card → (redPoints r).card≤84 →
    AllParityWindows69 (extend139 r) → AllAdjacentWindows69 (extend139 r) →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_all_69_windows : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithAllWindows69 := by
  rw [h4_iff_range_and_parity_windows69]
  constructor
  · intro h r hr hb lo hi parity _ ending penult tail
    exact h r hr hb lo hi parity ending penult tail
  · intro h r hr hb lo hi parity ending penult tail
    exact h r hr hb lo hi parity (original_adjacent_windows69 r hr hb) ending penult tail

#print axioms original_adjacent_windows69
#print axioms h4_iff_all_69_windows
end Green17Dyadic

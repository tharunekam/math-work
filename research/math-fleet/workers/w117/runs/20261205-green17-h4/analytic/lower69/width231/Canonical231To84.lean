import SharpWidth231
import H4Boundary139
import H4Range84

/-! Apply the sharp 231-cell parity result at every legal starting position in the registered 278-cell H4 coloring. -/

namespace Green17Dyadic
open Green17Prefix204 Green17Tight139

def AllParityWindows69 (f : Nat → Bool) : Prop :=
  ∀ s : Nat, s+136<278 → 5≤count (fun j => f (s+2*j)) 0 69

theorem original_parity_windows69 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    AllParityWindows69 (extend139 r) :=
  Green17Long69.original_five (extend139 r) (original139 r hr hb)

def H4WithParityWindows69To84 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21≤(redPoints r).card → (redPoints r).card≤84 → AllParityWindows69 (extend139 r) →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range_and_parity_windows69 :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithParityWindows69To84 := by
  rw [h4_iff_range_21_to_84]
  constructor
  · intro h r hs hb lo hi _ a b t
    exact h r hs hb lo hi a b t
  · intro h r hs hb lo hi a b t
    exact h r hs hb lo hi (original_parity_windows69 r hs hb) a b t

#print axioms original_parity_windows69
#print axioms h4_iff_range_and_parity_windows69
end Green17Dyadic

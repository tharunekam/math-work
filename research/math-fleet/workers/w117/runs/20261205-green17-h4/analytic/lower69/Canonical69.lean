import Diagonal69
import H4Boundary139
import H4Range96

/-! Each exact four-red 69-term subprogression and both opposite-parity obstructions apply to the registered H4. -/

namespace Green17Dyadic
open Green17Prefix204 Green17Tight139 Green17Four69

def ShapeConditions69 (f : Nat → Bool) : Prop :=
  (∀ s d e : Nat, 0<d → e≤4 → s+(68+e)*d<278 → count (grid f s d) 0 (69+e)≤4 →
    ∃ t : Nat, 13+e≤t ∧ t≤16 ∧ ∀ i : Nat, i<69+e →
      (grid f s d i=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39)) ∧
  (5≤count (grid f 0 2) 0 69 ∨ 5≤count (grid f 139 2) 0 69) ∧
  (5≤count (grid f 1 2) 0 69 ∨ 5≤count (grid f 138 2) 0 69)

theorem original_shapes69 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    ShapeConditions69 (extend139 r) := by
  have m := original139 r hr hb
  exact ⟨on_extended_grid verified (extend139 r) m,at_least_five_0_139 _ m,at_least_five_1_138 _ m⟩

def H4WithRangeAndShapes69 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21≤(redPoints r).card → (redPoints r).card≤96 → ShapeConditions69 (extend139 r) →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range_and_shapes69 : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRangeAndShapes69 := by
  rw [h4_iff_range_21_to_96]
  constructor
  · intro h r hs hb lo hi _ a b t
    exact h r hs hb lo hi a b t
  · intro h r hs hb lo hi a b t
    exact h r hs hb lo hi (original_shapes69 r hs hb) a b t

#print axioms original_shapes69
#print axioms h4_iff_range_and_shapes69
end Green17Dyadic

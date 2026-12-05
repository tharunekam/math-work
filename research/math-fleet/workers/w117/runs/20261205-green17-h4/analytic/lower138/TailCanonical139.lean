import H4Boundary139
import H4Range96
import TailRows139

/-! Incorporate the right-tail singleton and its relative order into the exact canonical cardinality range. -/

namespace Green17Dyadic
open Green17Tight139 Green17Prefix204

def OrderedRightTail (f : Nat → Bool) : Prop :=
  ThinTail f ∧ (∃ k : Nat, 261≤k ∧ k≤274 ∧ f k=true ∧
    ∀ j : Nat, 261≤j → j≤275 → f j=true → j=k) ∧
  (∀ i j : Nat, i<j → j<14 → f (244+i)=true → f (261+j)=true → False)

theorem original_twenty_one_tail (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (small : (redPoints r).card≤21) : EmptyBorders (extend139 r) 0 ∨ OrderedRightTail (extend139 r) := by
  let f := extend139 r
  have m : Original278 f := original139 r hr hb
  have cap : count f 0 278≤21 := original_count_cap r small
  by_cases left : count f 0 139≤10
  · exact Or.inl (empty_half f m 0 (by decide) left)
  · have halves := count_join f 0 139 139
    change count f 0 278=count f 0 139+count f 139 139 at halves
    have right : count f 139 139≤10 := by omega
    have thin := thin_right_half f m right
    exact Or.inr ⟨thin,unique_tail f thin,right_order f m right⟩

def H4WithRange21To96AndTail : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21≤(redPoints r).card → (redPoints r).card≤96 →
    ((redPoints r).card=21 → EmptyBorders (extend139 r) 0 ∨ OrderedRightTail (extend139 r)) →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range_21_to_96_and_tail :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange21To96AndTail := by
  rw [h4_iff_range_21_to_96]
  constructor
  · intro h r hr hb lo hi _ b c tail
    exact h r hr hb lo hi b c tail
  · intro h r hr hb lo hi b c tail
    exact h r hr hb lo hi (fun z => original_twenty_one_tail r hr hb (by omega)) b c tail

#print axioms original_twenty_one_tail
#print axioms h4_iff_range_21_to_96_and_tail
end Green17Dyadic

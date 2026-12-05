import Early23Exact
import H4Boundary139
import H4Range96

/-! Registered H4 specializes to at least 23 reds once the two specified original finite refutations are supplied. -/

namespace Green17Dyadic
open Green17Prefix204 Green17Tight139

theorem count_le_original_card (r : Fin 278 → Bool) :
    count (extend139 r) 0 278 ≤ (redPoints r).card := by
  let pts := (List.range 278).filter (extend139 r)
  have packet : Green17Local.Packet r 0 278 pts.length := by
    refine ⟨pts,rfl,List.nodup_range.filter _,?_⟩
    intro j hj
    have both := List.mem_filter.mp (show j∈(List.range 278).filter (extend139 r) from hj)
    exact ⟨Nat.zero_le _,List.mem_range.mp both.1,both.2⟩
  have lower := Green17Cardinality.packet_card r 0 278 pts.length (by decide) packet
  have sub : (Green17Cardinality.localRed r 0 278).card≤(redPoints r).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa only [pts,count_range] using Nat.le_trans lower sub

theorem original_twenty_three_if_refuted
    (low : ∀ f : Nat → Bool, Green17Prefix138.LocalModel f → False) (early : Green17Early23Exact.NoEarly)
    (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) : 23≤(redPoints r).card :=
  Nat.le_trans (Green17Early23Exact.twenty_three low early (extend139 r) (original139 r hr hb))
    (count_le_original_card r)

def H4WithEarly23To96 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    23≤(redPoints r).card → (redPoints r).card≤96 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_23_to_96_if_refuted
    (low : ∀ f : Nat → Bool, Green17Prefix138.LocalModel f → False) (early : Green17Early23Exact.NoEarly) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithEarly23To96 := by
  rw [h4_iff_range_21_to_96]
  constructor
  · intro h r hr hb l u a b t
    exact h r hr hb (by omega) u a b t
  · intro h r hr hb _ u a b t
    exact h r hr hb (original_twenty_three_if_refuted low early r hr hb) u a b t

#print axioms count_le_original_card
#print axioms original_twenty_three_if_refuted
#print axioms h4_iff_23_to_96_if_refuted
end Green17Dyadic

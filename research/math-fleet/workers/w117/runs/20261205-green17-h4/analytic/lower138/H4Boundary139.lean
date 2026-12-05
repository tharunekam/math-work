import H4TwentyOne
import HalfDisjunction
import Window204

/-! Exact original H4 reduced further on the cardinality-21 branch by 18 forced blue borders in at least one half. -/

namespace Green17Dyadic
open Green17Tight139 Green17Prefix204

def extend139 (r : Fin 278 → Bool) (j : Nat) := r (Fin.ofNat 278 j)

theorem original139 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    Original278 (extend139 r) where
  free a d pos lim r0 r1 r2 := by
    apply hr ⟨a,by omega⟩ ⟨d,by omega⟩ pos lim
    intro t
    change r (Fin.ofNat 278 (a+t.val*d))=true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h,extend139] using r0
    · simpa [h,extend139] using r1
    · simpa [h,extend139] using r2
  hit a d pos lim := by
    obtain ⟨t,bit⟩ := Green17Local.band_hit r hb 0 a d pos (by omega)
    exact ⟨t.val,t.isLt,by simpa [extend139,Green17Band85.red] using bit⟩

theorem original_count_cap (r : Fin 278 → Bool) (small : (redPoints r).card ≤ 21) :
    count (extend139 r) 0 278 ≤ 21 := by
  by_contra no
  let pts := (List.range 278).filter (extend139 r)
  have bound : 22≤pts.length := by
    have high : 22≤count (extend139 r) 0 278 := by omega
    simpa [pts,count_range] using high
  have nd : pts.Nodup := List.nodup_range.filter _
  have packet : Green17Local.Packet r 0 278 22 := by
    refine ⟨pts.take 22,by rw [List.length_take,Nat.min_eq_left bound],
      nd.sublist (List.take_sublist _ _),?_⟩
    intro j hj
    have both := List.mem_filter.mp (List.mem_of_mem_take hj : j∈(List.range 278).filter (extend139 r))
    exact ⟨Nat.zero_le _,List.mem_range.mp both.1,both.2⟩
  have lower := Green17Cardinality.packet_card r 0 278 22 (by decide) packet
  have card : (Green17Cardinality.localRed r 0 278).card ≤ (redPoints r).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

theorem borders_in_original_twenty_one (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (small : (redPoints r).card≤21) : EmptyBorders (extend139 r) 0 ∨ EmptyBorders (extend139 r) 139 :=
  empty_borders_of_twenty_one _ (original139 r hr hb) (original_count_cap r small)

def H4WithBoundaryCases : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21≤(redPoints r).card → (redPoints r).card≤140 →
    ((redPoints r).card=21 → EmptyBorders (extend139 r) 0 ∨ EmptyBorders (extend139 r) 139) →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_twenty_one_boundary_cases :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithBoundaryCases := by
  rw [h4_iff_twenty_one]
  constructor
  · intro h r hr hb lo hi _ b c tail
    exact h r hr hb lo hi b c tail
  · intro h r hr hb lo hi b c tail
    exact h r hr hb lo hi (fun exact21 => borders_in_original_twenty_one r hr hb (by omega)) b c tail

#print axioms borders_in_original_twenty_one
#print axioms h4_iff_twenty_one_boundary_cases
end Green17Dyadic

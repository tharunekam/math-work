import Mathlib.Data.Fintype.Card
import Twenty

/-! Relate distinct natural positions to the red Finset in the registered H4 statement. -/

namespace Green17Cardinality

open Green17Band85 Green17Local Green17Twenty

abbrev redPoints (r : Fin 278 → Bool) :=
  (Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)

def localRed (r : Fin 278 → Bool) (s n : Nat) :=
  (redPoints r).filter (fun i => s ≤ i.val ∧ i.val < s+n)

private theorem card_of_indices (l : List Nat) (nd : l.Nodup)
    (target : Finset (Fin 278)) (bound : ∀ i ∈ l, i < 278)
    (member : ∀ i ∈ l, Fin.ofNat 278 i ∈ target) : l.length ≤ target.card := by
  have q := Finset.card_le_card_of_injOn (s := l.toFinset) (t := target)
    (fun i : Nat => Fin.ofNat 278 i) (fun i hi => member i (List.mem_toFinset.mp hi)) (by
      intro i hi j hj eqn
      have v := congrArg Fin.val eqn
      change i%278 = j%278 at v
      rwa [Nat.mod_eq_of_lt (bound i (List.mem_toFinset.mp hi)),
        Nat.mod_eq_of_lt (bound j (List.mem_toFinset.mp hj))] at v)
  simpa only [List.toFinset_card_of_nodup nd] using q

theorem packet_card (r : Fin 278 → Bool) (s n k : Nat) (endp : s+n ≤ 278)
    (h : Packet r s n k) : k ≤ (localRed r s n).card := by
  obtain ⟨l,hn,nd,pts⟩ := h
  rw [←hn]
  have bound (i : Nat) (hi : i ∈ l) : i < 278 := by have := pts i hi; omega
  apply card_of_indices l nd _ bound
  intro i hi
  have p := pts i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.2.2⟩, ?_⟩
  change s ≤ i%278 ∧ i%278 < s+n
  rw [Nat.mod_eq_of_lt (bound i hi)]
  exact ⟨p.1,p.2.1⟩

theorem five_in_73 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (endp : s+73 ≤ 278) : 5 ≤ (localRed r s 73).card :=
  packet_card r s 73 5 endp (five r hr hb s endp)

theorem six_in_85 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (endp : s+85 ≤ 278) : 6 ≤ (localRed r s 85).card :=
  packet_card r s 85 6 endp (six r hr hb s endp)

theorem nineteen_before_272 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    19 ≤ (localRed r 0 272).card :=
  packet_card r 0 272 19 (by decide) (nineteen_witnesses r hr hb)

theorem twenty (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    20 ≤ (redPoints r).card := by
  have members (i : Nat) (hi : i ∈ redIndices r) :
      i < 278 ∧ r (Fin.ofNat 278 i) = true := by
    obtain ⟨range, red⟩ := List.mem_filter.mp hi
    exact ⟨List.mem_range.mp range,red⟩
  have nodup : (redIndices r).Nodup := List.nodup_range.filter _
  apply Nat.le_trans (twenty_red_indices r hr hb)
  apply card_of_indices (redIndices r) nodup _ (fun i hi => (members i hi).1)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(members i hi).2⟩

#print axioms five_in_73
#print axioms six_in_85
#print axioms nineteen_before_272
#print axioms twenty
end Green17Cardinality

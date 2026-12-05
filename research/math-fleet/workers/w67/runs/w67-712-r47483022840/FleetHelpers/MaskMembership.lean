import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.MaskMembership

open FleetHelpers.LinkGeometry FleetHelpers.LinkCertificate
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies

/-- At each valid index of a duplicate-free dictionary, a mask bit exactly
decides membership of that registered finite object. -/
theorem selected_get {α : Type*} [DecidableEq α] (d : α) (l : List α) (mask i : Nat)
    (hn : l.Nodup) (hi : i < l.length) :
    l[i] ∈ selected d l mask ↔ mask.testBit i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨hjr,hb⟩ := List.mem_filter.mp hj
    have hjlt := List.mem_range.mp hjr
    have eq : l[j] = l[i] := by simpa [hjlt] using he
    have same : j = i := (List.getElem_inj hn).mp eq
    exact same ▸ hb
  · intro hb
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hb⟩,by simp [hi]⟩

theorem selected_lookup {α : Type*} [DecidableEq α] (d : α) (l : List α) (mask i : Nat)
    (hn : l.Nodup) {e : α} (h : l[i]? = some e) :
    e ∈ selected d l mask ↔ mask.testBit i = true := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [← eq]
  exact selected_get d l mask i hn hi

theorem rank_lookup (t : List Nat) (rows : List (List Nat)) (ht : t ∈ rows) :
    rows[rank t rows]? = some t := by
  induction rows with
  | nil => simp at ht
  | cons a as ih =>
    by_cases head : t = a
    · subst a
      simp [rank]
    · have tail : t ∈ as := (List.mem_cons.mp ht).resolve_left head
      simpa [rank, head] using ih tail

theorem family_iff_bit (n mask : Nat) (t : List Nat) (ht : t ∈ triples n)
    (hn : (tripleRows n).Nodup) :
    asEdge n t ∈ family n mask ↔ mask.testBit (rank t (triples n)) = true := by
  apply selected_lookup ∅ (tripleRows n) mask _ hn
  simp [tripleRows,rank_lookup _ _ ht]

theorem pair_family_iff_bit (n mask : Nat) (t : List Nat) (ht : t ∈ pairs n)
    (hn : (pairRows n).Nodup) :
    asEdge n t ∈ pairFamily n mask ↔ mask.testBit (rank t (pairs n)) = true := by
  apply selected_lookup ∅ (pairRows n) mask _ hn
  simp [pairRows,rank_lookup _ _ ht]

#print axioms family_iff_bit
end FleetHelpers.MaskMembership

import FleetHelpers.MaximumDeletion
import FleetHelpers.MaskMembership

namespace FleetHelpers.IncidenceDegree

open FleetHelpers.MaximumDeletion FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies
open FleetHelpers.RegisteredLinks FleetHelpers.LinkCertificate

private theorem lookup_nodup {α : Type*} (d : α) (dict : List α) (hn : dict.Nodup)
    (idx : List Nat) (distinct : idx.Nodup) (bounded : ∀ i ∈ idx, i < dict.length) :
    (idx.map (fun i => dict[i]?.getD d)).Nodup := by
  induction idx with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have hi := bounded i (by simp)
    have hrest : ∀ j ∈ rest, j < dict.length :=
      fun j hj => bounded j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail hrest⟩
    intro h
    obtain ⟨j,hj,equal⟩ := List.mem_map.mp h
    have hj' := hrest j hj
    have eqji : j = i := (List.getElem_inj hn).mp (by simpa [hi,hj'] using equal)
    exact fresh (eqji ▸ hj)

/-- Filtering a decoded mask and counting its genuine finite objects agrees
with counting the corresponding active positions in a duplicate-free dictionary. -/
theorem filtered_selected_card {α : Type*} [DecidableEq α] (d : α)
    (dict : List α) (hn : dict.Nodup) (mask : Nat) (f : α → Prop) [DecidablePred f] :
    ((selected d dict mask).filter f).card =
      ((present dict.length mask).filter (fun i => decide (f (dict[i]?.getD d)))).length := by
  let idx := present dict.length mask
  let val := fun i : Nat => dict[i]?.getD d
  have nd : (idx.map val).Nodup := lookup_nodup d dict hn idx
    (List.nodup_range.filter _) (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1)
  have agree :
      ((idx.map val).filter (fun x => decide (f x))).toFinset = (selected d dict mask).filter f := by
    ext x
    simp [selected,idx,val]
  rw [← agree,List.toFinset_card_of_nodup (nd.filter _)]
  simp only [List.filter_map,List.length_map]
  rfl

/-- Dictionary positions whose natural-label edge contains the given vertex. -/
def star (dict : List (List Nat)) (u : Nat) : List Nat :=
  (List.range dict.length).filter fun i => decide (u ∈ dict[i]?.getD [])

private theorem active_star (n : Nat) (dict : List (List Nat)) (u : Fin n) (i : Nat) :
    u ∈ ((dict.map (asEdge n))[i]?.getD ∅) ↔ i ∈ star dict u.val := by
  by_cases hi : i < dict.length
  · simp [hi,asEdge,star]
  · simp [hi,star]

theorem degree_decoded (n : Nat) (dict : List (List Nat))
    (hn : (dict.map (asEdge n)).Nodup) (mask : Nat) (u : Fin n) :
    degree (selected ∅ (dict.map (asEdge n)) mask) u =
      ((present dict.length mask).filter (fun i => decide (i ∈ star dict u.val))).length := by
  unfold degree
  rw [filtered_selected_card _ _ hn]
  simp only [List.length_map,active_star]

/-- Registered pair degree computed from the exact active bits of any link mask. -/
theorem pair_family_degree (n mask : Nat) (u : Fin n) (hn : (pairRows n).Nodup) :
    degree (pairFamily n mask) u =
      ((present (pairs n).length mask).filter (fun i => decide (i ∈ star (pairs n) u.val))).length :=
  degree_decoded n (pairs n) hn mask u

/-- Registered old-triple degree computed in the same convention. -/
theorem triple_family_degree (n mask : Nat) (u : Fin n) (hn : (tripleRows n).Nodup) :
    degree (family n mask) u =
      ((present (triples n).length mask).filter (fun i => decide (i ∈ star (triples n) u.val))).length :=
  degree_decoded n (triples n) hn mask u

/-- Conversely, an arbitrary genuine pair family's registered encoding has
the exact numeric degree at every old vertex. -/
theorem encoded_pair_degree {n : Nat} (P : Finset (Finset (Fin n))) (u : Fin n)
    (sub : P ⊆ (pairRows n).toFinset) (hn : (pairRows n).Nodup) :
    degree P u = ((present (pairs n).length (pairMask P)).filter
      (fun i => decide (i ∈ star (pairs n) u.val))).length := by
  have same : pairFamily n (pairMask P) = P := selected_encode ∅ _ P sub
  exact (congrArg (fun A => degree A u) same).symm.trans (pair_family_degree n _ u hn)

#print axioms encoded_pair_degree
#print axioms triple_family_degree
end FleetHelpers.IncidenceDegree

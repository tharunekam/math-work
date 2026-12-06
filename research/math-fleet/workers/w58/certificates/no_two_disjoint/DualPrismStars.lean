import DualPrismLayer

/-! Read a three-dimensional coordinate facet of a horizontal layer.
The finite test has twelve edge bits and is independent of the ambient
five-cube graph. -/

namespace MathFleet.W58.DualPrismStars

open NoTwoIncidenceCNF DualPrismCertificate DualPrismGraph DualPrismMask DualPrismRelative DualPrismLayer

def freeAxes (u : Fin 8) : List Nat := (List.range 4).filter (fun i => i != u.val/2)

def liftVertex (u : Fin 8) (upper : Bool) (v : Nat) : Nat :=
  (if upper then 16 else 0) + (u.val % 2) * 2^(u.val/2) +
    ((List.range 3).map (fun j => if v.testBit j then 2^((freeAxes u)[j]!) else 0)).sum

def localEdges3 : List (Nat × Nat) :=
  [(0,1),(0,2),(1,3),(2,3),(4,5),(4,6),(5,7),(6,7),(0,4),(1,5),(2,6),(3,7)]

def liftedEdge (u : Fin 8) (upper : Bool) (j : Nat) : Nat × Nat :=
  let e := localEdges3[j]!
  (liftVertex u upper e.1, liftVertex u upper e.2)

def signedFixed (u : Fin 8) (j : Fin 6) : Nat :=
  let s := ([4,5,2,0,1,3] : List Nat)[j.val]!
  2*(freeAxes u)[s/2]! + s%2

def facetFace (u : Fin 8) (j : Fin 6) : Fin 24 :=
  let v := signedFixed u j
  ⟨dualPairs.idxOf (min u.val v, max u.val v) % 24, Nat.mod_lt _ (by decide)⟩

def corners3 (j : Fin 6) : List Nat :=
  match j.val with
  | 0 => [0,1,2,3]
  | 1 => [4,5,6,7]
  | 2 => [0,1,4,5]
  | 3 => [0,2,4,6]
  | 4 => [1,3,5,7]
  | _ => [2,3,6,7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chart :
    (∀ (u : Fin 8) (upper : Bool) (j : Fin 6),
      let f := number (horizontal (facetFace u j) upper)
      f < (squares 5).length ∧ squareEndpoints (squareAt 5 f) =
        (slots j).map (liftedEdge u upper) ∧
      (∀ v : Fin 8, v.val ∈ corners3 j → liftVertex u upper v.val ∈ corners (squareAt 5 f))) ∧
    (∀ (u : Fin 8) (upper : Bool) (i j : Fin 6), number (horizontal (facetFace u i) upper) =
      number (horizontal (facetFace u j) upper) → i = j) ∧
    (∀ (u : Fin 8) (j : Fin 6), meets u.val (dual (facetFace u j)) = true) ∧
    (∀ (u : Fin 8) (k : Fin 24), meets u.val (dual k) = true → ∃ j : Fin 6, facetFace u j = k) ∧
    (∀ (u : Fin 8) (upper : Bool) (v : Fin 8), liftVertex u upper v.val < 2^5) := by
  decide +kernel

private theorem in_slots (j : Fin 6) : ∀ i ∈ slots j, i < 12 := by
  intro i hi
  fin_cases j <;> simp [slots] at hi <;> omega

def faceFlags (m : Fin 4096) (j : Fin 6) : List Bool :=
  (slots j).map fun i => m.val.testBit i

def empty (m : Fin 4096) (j : Fin 6) : Bool := (faceFlags m j).all fun t => !t

def holes (m : Fin 4096) : Finset (Fin 6) :=
  Finset.univ.filter fun j => empty m j = true

def atSite (m : Fin 4096) (v : Fin 8) : Finset (Fin 6) :=
  (holes m).filter fun j => v.val ∈ corners3 j

instance (v : Nat) : Decidable (Allowed v) := by unfold Allowed; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Six graph faces with sizes zero, one or three and at most two empty
faces at any corner have either zero or two empty faces altogether. -/
private theorem cube_rule : ∀ m : Fin 4096,
    (∀ j : Fin 6, Allowed ((faceFlags m j).map bitValue).sum) →
    (∀ v : Fin 8, (atSite m v).card ≤ 2) →
    (holes m).card = 0 ∨ (holes m).card = 2 := by
  decide +kernel

noncomputable def edgeWord (H : SimpleGraph (Cube 5)) (u : Fin 8) (upper : Bool) : Fin 4096 :=
  let data := List.ofFn fun i : Fin 12 => present H (liftedEdge u upper i.val)
  ⟨bits data, by simpa only [data, List.length_ofFn] using bits_bound data⟩

private theorem edge_read (H : SimpleGraph (Cube 5)) (u : Fin 8) (upper : Bool) (i : Fin 12) :
    (edgeWord H u upper).val.testBit i.val = present H (liftedEdge u upper i.val) := by
  unfold edgeWord
  rw [bits_lookup, List.getElem?_ofFn, dif_pos i.isLt]

theorem read_faces (H : SimpleGraph (Cube 5)) (u : Fin 8) (upper : Bool) (j : Fin 6) :
    graphFlags H (number (horizontal (facetFace u j) upper)) = faceFlags (edgeWord H u upper) j := by
  change (squareEndpoints (squareAt 5 (number (horizontal (facetFace u j) upper)))).map (present H) = _
  rw [(chart.1 u upper j).2.1]
  simp only [List.map_map, Function.comp_def, faceFlags]
  apply List.map_congr_left
  intro i hi
  exact (edge_read H u upper ⟨i, in_slots j i hi⟩).symm

private theorem read_empty (H : SimpleGraph (Cube 5)) (u : Fin 8) (upper : Bool) (j : Fin 6) :
    graphEmpty H (number (horizontal (facetFace u j) upper)) = empty (edgeWord H u upper) j := by
  unfold graphEmpty empty
  rw [read_faces]

/-- The signed-coordinate star in the actual graph has size zero or two. -/
theorem zero_or_two (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (upper : Bool) (u : Fin 8) :
    (star H upper u).card = 0 ∨ (star H upper u).card = 2 := by
  let m := edgeWord H u upper
  let g : Fin 6 ↪ Nat :=
    ⟨fun j => number (horizontal (facetFace u j) upper), fun _ _ hh => chart.2.1 u upper _ _ hh⟩
  let h : Fin 6 ↪ Fin 24 :=
    ⟨facetFace u, fun _ _ hh => g.injective (congrArg (fun k => number (horizontal k upper)) hh)⟩
  have allowed (j : Fin 6) : Allowed ((faceFlags m j).map bitValue).sum := by
    have hg := ha _ (chart.1 u upper j).1
    rwa [read_faces] at hg
  have cap (v : Fin 8) : (atSite m v).card ≤ 2 := by
    let x := liftVertex u upper v.val
    have sub : (atSite m v).map g ⊆ graphEmptyIncidence H x := by
      intro f hf
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hf
      subst f
      obtain ⟨hholes, hc⟩ := Finset.mem_filter.mp hj
      have hz := (Finset.mem_filter.mp hholes).2
      have hdata := chart.1 u upper j
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdata.1, hdata.2.2 v hc,
        (read_empty H u upper j).trans hz⟩
    have hcard := Finset.card_le_card sub
    rw [Finset.card_map] at hcard
    exact hcard.trans (hi x (chart.2.2.2.2 u upper v))
  have agree : (holes m).map h = star H upper u := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, chart.2.2.1 u j,
        (read_empty H u upper j).trans (Finset.mem_filter.mp hj).2⟩
    · intro hk
      obtain ⟨hm, he⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨j, hj⟩ := chart.2.2.2.1 u k hm
      refine Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
      rw [← read_empty H u upper j, hj]
      exact he
  have hc := cube_rule m allowed cap
  rw [← agree, Finset.card_map]
  exact hc

theorem graph_admissible (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (upper : Bool) (a : Nat) (hr : Represents H upper a) :
    admissible a = true := admissible_of_star_counts H upper a hr hi (zero_or_two H ha hi upper)

/-- The only four-cube structure hypothesis remaining in the relative
five-cube exclusion is a common moving axis on the horizontal and side facets. -/
theorem normalized_disjoint_impossible (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (hs : SideCommon H)
    (cl : LayerCommon H false) (cu : LayerCommon H true)
    (hl : graphEmpty H (number ⟨0,1,0⟩) = true)
    (hu : graphEmpty H (number ⟨2,3,16⟩) = true) : False := by
  obtain ⟨ol, ou, a, b, hA, hB⟩ := prescribed_layer_encodings H hl hu cl cu
  exact impossible_of_graph_encodings H ha hi hs ol ou a b hA hB
    (graph_admissible H ha hi false _ hA) (graph_admissible H ha hi true _ hB)

#print axioms zero_or_two
#print axioms graph_admissible
#print axioms normalized_disjoint_impossible

end MathFleet.W58.DualPrismStars

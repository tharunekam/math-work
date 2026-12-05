import ExteriorBalance

/-! The triangle-free-root subcase at all orders up to twenty. -/

namespace W141.LeafPaths

open SimpleGraph Finset

theorem triangle_free_vertex_forces_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (regular : ∀ x, G.degree x = 4)
    (square : ¬cycleGraph 4 ⊑ G) (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    (order : Fintype.card V ≤ 20) : cycleGraph 8 ⊑ G := by
  classical
  by_contra eight
  let L := secondLayer G v
  let U := exterior G v
  let F := G.induce (L : Set V)
  let label (w : V) := if h : w ∈ L then rootParent G v square ⟨w, h⟩ else v
  let group (w : ↥L) := label w.val
  have labelEdges {w : V} (hw : w ∈ L) : G.Adj v (label w) ∧ G.Adj (label w) w := by
    simpa [label, hw] using rootParent_edges G v square ⟨w, hw⟩
  have uniqueGroup {u x y : V} (out : Away G v u) (hx : x ∈ L) (hy : y ∈ L)
      (ux : G.Adj u x) (uy : G.Adj u y) (same : label x = label y) : x = y := by
    have eq : (⟨x,hx⟩ : ↥L) = ⟨y,hy⟩ := distinct_neighbor_groups G v square out ux uy
      (by simpa [label, hx, hy] using same)
    exact congrArg (fun z : ↥L => z.val) eq
  have sep : ∀ {d e f : ↥L}, F.Adj d e → F.Adj d f → group e = group f → e = f := by
    intro d e f de df same
    exact Subtype.ext (uniqueGroup (layer_away G v triangle d.property) e.property f.property de df same)
  have paths : ∀ {a b c d e : ↥L}, F.Adj a b → F.Adj b c → F.Adj c d →
      F.Adj d e → [a,b,c,d,e].Nodup → group a = group e := by
    intro a b c d e ab bc cd de nd
    by_contra different
    obtain ⟨va, pa⟩ := labelEdges a.property
    obtain ⟨ve, pe⟩ := labelEdges e.property
    apply eight
    apply cycle_of_leaf_path G va ve pa pe.symm different ab bc cd de
    · change [a.val,b.val,c.val,d.val,e.val].Nodup
      simpa only [List.map_cons, List.map_nil] using
        (List.Nodup.map (f := (Subtype.val : ↥L → V)) Subtype.val_injective nd)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact layer_away G v triangle a.property
      · exact layer_away G v triangle b.property
      · exact layer_away G v triangle c.property
      · exact layer_away G v triangle d.property
      · exact layer_away G v triangle e.property
  obtain ⟨_, empty, count⟩ := exterior_balance G v regular square eight triangle order
  change incidence G U U = 0 at empty
  change incidence G L L = 24 at count
  have twelve : L.card = 12 := twelve_leaves G v regular square
  have outsideNeighbors {q : V} (hq : q ∈ U) : G.neighborFinset q ⊆ L := by
    have single : degreeIn G U q ≤ incidence G U U :=
      Finset.single_le_sum (fun u _ => Nat.zero_le (degreeIn G U u)) hq
    have total := outside_degree G v regular hq
    change degreeIn G L q + degreeIn G U q = 4 at total
    have allFour : (L.filter (G.Adj q)).card = 4 := by
      rw [← degreeIn_eq_card G L q]
      omega
    have subset : L.filter (G.Adj q) ⊆ G.neighborFinset q :=
      fun _ h => (G.mem_neighborFinset q _).mpr (Finset.mem_filter.mp h).2
    have eq := Finset.eq_of_subset_of_card_le subset
      (show (G.neighborFinset q).card ≤ (L.filter (G.Adj q)).card by
        rw [card_neighborFinset_eq_degree, regular q, allFour])
    rw [← eq]
    exact Finset.filter_subset _ _
  have high : ∃ w ∈ L, 2 ≤ degreeIn G L w := by
    by_contra none
    have thin (w : V) (hw : w ∈ L) : degreeIn G L w ≤ 1 := by
      by_contra fail
      exact none ⟨w, hw, by omega⟩
    have small : incidence G L L ≤ L.card := calc
      incidence G L L ≤ ∑ _ ∈ L, 1 := Finset.sum_le_sum thin
      _ = L.card := by simp
    omega
  obtain ⟨w, hw, large⟩ := high
  let start : ↥L := ⟨w,hw⟩
  have startHigh : 2 ≤ F.degree start := large.trans (degreeIn_eq_induced G L start).le
  have noSquare : ¬cycleGraph 4 ⊑ F := fun copy => square
    (copy.trans (show F ⊑ G from ⟨SimpleGraph.Copy.induce G (L : Set V)⟩))
  apply no_propagating_leaf_degrees F group noSquare sep paths _ startHigh
  intro x y xy many
  by_contra wrong
  have ys := leaf_nonparent_degree G v regular square triangle y.property
  change degreeIn G L y.val + degreeIn G U y.val = 3 at ys
  have cap : degreeIn G L y.val = F.degree y := degreeIn_eq_induced G L y
  have pos : 0 < (U.filter (G.Adj y.val)).card := by
    rw [← degreeIn_eq_card G U y.val]
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp pos
  obtain ⟨inU, yq⟩ := Finset.mem_filter.mp hq
  obtain ⟨out, noLeaf⟩ := (mem_exterior G v).mp inU
  have last : 0 < ((F.neighborFinset x).erase y).card := by
    rw [Finset.card_erase_of_mem ((F.mem_neighborFinset x y).mpr xy), card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp last
  obtain ⟨cy, xc'⟩ := Finset.mem_erase.mp hc
  have xc : F.Adj x c := (F.mem_neighborFinset x c).mp xc'
  have cyV : c.val ≠ y.val := fun eq => cy (Subtype.ext eq)
  have outsideEach (t : ↥L) : t.val ≠ q := fun eq => noLeaf (eq ▸ t.property)
  have nd : [c.val,x.val,y.val,q].Nodup := by
    have cx : c.val ≠ x.val := (show G.Adj x.val c.val from xc).ne.symm
    have xy' : x.val ≠ y.val := (show G.Adj x.val y.val from xy).ne
    simp [cx, cyV, outsideEach c, xy', outsideEach x, outsideEach y]
  apply eight
  apply exterior_path_closes G (v := v) (q := q) (a := y.val) (b := x.val) (c := c.val)
    (G.neighborFinset q) label
    (by rw [card_neighborFinset_eq_degree, regular q])
  · intro i hi j hj eq
    exact uniqueGroup out (outsideNeighbors inU hi) (outsideNeighbors inU hj)
      ((G.mem_neighborFinset q i).mp hi) ((G.mem_neighborFinset q j).mp hj) eq
  · intro i hi
    have leaf := outsideNeighbors inU hi
    exact ⟨(G.mem_neighborFinset q i).mp hi, layer_away G v triangle leaf, labelEdges leaf⟩
  · exact (labelEdges c.property).1
  · exact (labelEdges c.property).2
  · exact yq.symm
  · exact (show G.Adj x.val y.val from xy).symm
  · exact xc
  · exact nd
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact layer_away G v triangle c.property
    · exact layer_away G v triangle x.property
    · exact layer_away G v triangle y.property
    · exact out

end W141.LeafPaths

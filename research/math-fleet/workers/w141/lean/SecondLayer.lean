import LeafPaths

/-! The second layer of a triangle-free vertex in a four-regular graph.
Every leaf has a unique parent. Parent labels distinguish the neighbors of
any other vertex outside the root's closed neighborhood. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (v : V)

def secondLayer : Finset V :=
  (G.neighborFinset v).biUnion fun p => (G.neighborFinset p).erase v

theorem layer_membership {x : V} :
    x ∈ secondLayer G v ↔ x ≠ v ∧ ∃ p, G.Adj v p ∧ G.Adj p x := by
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
    exact ⟨ne, p, (G.mem_neighborFinset v p).mp hp, (G.mem_neighborFinset p x).mp mem⟩
  · rintro ⟨ne, p, vp, px⟩
    exact Finset.mem_biUnion.mpr ⟨p, (G.mem_neighborFinset v p).mpr vp,
      Finset.mem_erase.mpr ⟨ne, (G.mem_neighborFinset p x).mpr px⟩⟩

theorem layer_away (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    {x : V} (hx : x ∈ secondLayer G v) : Away G v x := by
  obtain ⟨ne, p, vp, px⟩ := (layer_membership G v).mp hx
  exact ⟨ne, triangle p x vp px⟩

theorem parents_unique (square : ¬cycleGraph 4 ⊑ G) {x : V}
    (hx : x ∈ secondLayer G v) : ∃! p, G.Adj v p ∧ G.Adj p x := by
  obtain ⟨ne, p, vp, px⟩ := (layer_membership G v).mp hx
  refine ⟨p, ⟨vp, px⟩, ?_⟩
  intro q hq
  by_contra qp
  exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four hq.1 hq.2 px.symm vp.symm ne.symm qp)

noncomputable def rootParent (square : ¬cycleGraph 4 ⊑ G) (x : ↥(secondLayer G v)) : V :=
  Classical.choose (parents_unique G v square x.property).exists

theorem rootParent_edges (square : ¬cycleGraph 4 ⊑ G) (x : ↥(secondLayer G v)) :
    G.Adj v (rootParent G v square x) ∧ G.Adj (rootParent G v square x) x.val :=
  Classical.choose_spec (parents_unique G v square x.property).exists

theorem distinct_neighbor_groups (square : ¬cycleGraph 4 ⊑ G) {u : V}
    (outside : Away G v u) {x y : ↥(secondLayer G v)} (ux : G.Adj u x.val)
    (uy : G.Adj u y.val) (same : rootParent G v square x = rootParent G v square y) :
    x = y := by
  obtain ⟨vp, px⟩ := rootParent_edges G v square x
  have py := (rootParent_edges G v square y).2
  rw [← same] at py
  apply Subtype.ext
  by_contra distinct
  have up : u ≠ rootParent G v square x := by
    intro eq
    exact outside.2 (eq.symm ▸ vp)
  exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four ux px.symm py uy.symm up distinct)

theorem twelve_leaves (degree : ∀ u, G.degree u = 4) (square : ¬cycleGraph 4 ⊑ G) :
    (secondLayer G v).card = 12 := by
  let S := G.neighborFinset v
  let branch (p : V) := (G.neighborFinset p).erase v
  have three (p : V) (hp : p ∈ S) : (branch p).card = 3 := by
    have pv := ((G.mem_neighborFinset v p).mp hp).symm
    rw [show branch p = (G.neighborFinset p).erase v from rfl,
      Finset.card_erase_of_mem ((G.mem_neighborFinset p v).mpr pv),
      card_neighborFinset_eq_degree, degree p]
  have separate : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (branch p) (branch q) := by
    intro p hp q hq pq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨nv, px⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, qx⟩ := Finset.mem_erase.mp hy
    exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four
      ((G.mem_neighborFinset v p).mp hp) ((G.mem_neighborFinset p x).mp px)
      ((G.mem_neighborFinset q x).mp qx).symm ((G.mem_neighborFinset v q).mp hq).symm nv.symm pq)
  change (S.biUnion branch).card = 12
  rw [Finset.card_biUnion separate, Finset.sum_congr rfl (fun p hp => three p hp),
    Finset.sum_const, smul_eq_mul]
  change (G.neighborFinset v).card * 3 = 12
  rw [card_neighborFinset_eq_degree, degree v]

theorem closed_ball_card (degree : ∀ u, G.degree u = 4) (square : ¬cycleGraph 4 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x) :
    (insert v (G.neighborFinset v ∪ secondLayer G v)).card = 17 := by
  have disjoint : Disjoint (G.neighborFinset v) (secondLayer G v) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (layer_away G v triangle h).2 ((G.mem_neighborFinset v x).mp hx)
  have outside : v ∉ G.neighborFinset v ∪ secondLayer G v := by
    intro present
    rcases Finset.mem_union.mp present with h | h
    · exact (G.loopless.irrefl v) ((G.mem_neighborFinset v v).mp h)
    · exact ((layer_membership G v).mp h).1 rfl
  rw [Finset.card_insert_of_notMem outside, Finset.card_union_of_disjoint disjoint,
    card_neighborFinset_eq_degree, degree v, twelve_leaves G v degree square]

end

end W141.LeafPaths

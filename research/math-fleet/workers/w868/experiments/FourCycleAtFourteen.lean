import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic

namespace W868.CriticalBlocks

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem two_step_slots [DecidableEq V] [DecidableRel G.Adj]
    (unique : ∀ a b, a ≠ b → (G.commonNeighbors a b).Subsingleton)
    (regular : ∀ v, G.degree v = 4) (v : V) :
    ((G.neighborFinset v).biUnion fun u => (G.neighborFinset u).erase v).card = 12 := by
  let S (u : V) := (G.neighborFinset u).erase v
  have disj : ((G.neighborFinset v : Finset V) : Set V).PairwiseDisjoint S := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨xv,ax⟩ := Finset.mem_erase.mp hxa
    obtain ⟨_,bx⟩ := Finset.mem_erase.mp hxb
    exact ne (unique v x xv.symm
      ⟨(G.mem_neighborFinset _ _).mp ha, ((G.mem_neighborFinset _ _).mp ax).symm⟩
      ⟨(G.mem_neighborFinset _ _).mp hb, ((G.mem_neighborFinset _ _).mp bx).symm⟩)
  have size (u : V) (hu : u ∈ G.neighborFinset v) : (S u).card = 3 := by
    change ((G.neighborFinset u).erase v).card = 3
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm),
      G.card_neighborFinset_eq_degree,regular]
  change ((G.neighborFinset v).biUnion S).card = 12
  rw [Finset.card_biUnion disj,Finset.sum_congr rfl size]
  simp [G.card_neighborFinset_eq_degree,regular]

private theorem at_most_one_missing [DecidableEq V] [DecidableRel G.Adj]
    (order : Fintype.card V = 14)
    (unique : ∀ a b, a ≠ b → (G.commonNeighbors a b).Subsingleton)
    (regular : ∀ v, G.degree v = 4) (v : V) :
    {x ∈ G.neighborSet v | (G.commonNeighbors v x) = ∅}.Subsingleton := by
  intro x hx y hy
  by_contra xy
  let S := (G.neighborFinset v).biUnion fun u => (G.neighborFinset u).erase v
  have anti (t : V) (ht : G.commonNeighbors v t = ∅) : t ∉ S := by
    rintro mem
    obtain ⟨u,vu,tu⟩ := Finset.mem_biUnion.mp mem
    have h : u ∈ G.commonNeighbors v t :=
      ⟨(G.mem_neighborFinset _ _).mp vu,((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp tu).2).symm⟩
    rw [ht] at h
    exact h
  have vnot : v ∉ S := by
    rintro mem
    obtain ⟨u,_,vu⟩ := Finset.mem_biUnion.mp mem
    exact (Finset.mem_erase.mp vu).1 rfl
  have small : {v,x,y} ⊆ Sᶜ := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_compl.mpr vnot
    · exact Finset.mem_compl.mpr (anti _ hx.2)
    · exact Finset.mem_compl.mpr (anti _ hy.2)
  have le := Finset.card_le_card small
  have vsx : v ≠ x := (show G.Adj v x from hx.1).ne
  have vsy : v ≠ y := (show G.Adj v y from hy.1).ne
  have three : ({v,x,y} : Finset V).card = 3 := by simp [vsx,vsy,xy]
  rw [three,Finset.card_compl,order,two_step_slots unique regular] at le
  omega

private theorem all_edges_triangular [DecidableEq V] [DecidableRel G.Adj]
    (order : Fintype.card V = 14)
    (unique : ∀ a b, a ≠ b → (G.commonNeighbors a b).Subsingleton)
    (regular : ∀ v, G.degree v = 4) {v w : V} (edge : G.Adj v w) :
    (G.commonNeighbors v w).Nonempty := by
  let H := G.induce (G.neighborSet v)
  have sz : Fintype.card (G.neighborSet v) = 4 :=
    (G.card_neighborSet_eq_degree v).trans (regular v)
  have atMost (x : G.neighborSet v) : H.degree x ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact Subtype.ext (unique v x.val x.property.ne
      ⟨a.property,(H.mem_neighborFinset _ _).mp ha⟩ ⟨b.property,(H.mem_neighborFinset _ _).mp hb⟩)
  have emptyIff (x : G.neighborSet v) : H.degree x = 0 ↔ G.commonNeighbors v x.val = ∅ := by
    constructor
    · intro zero
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have yy : (⟨y,hy.1⟩ : G.neighborSet v) ∈ H.neighborFinset x := (H.mem_neighborFinset _ _).mpr hy.2
      have pos : 0 < H.degree x := Finset.card_pos.mpr ⟨_, yy⟩
      omega
    · intro empty
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have mem : y.val ∈ G.commonNeighbors v x.val := ⟨y.property,(H.mem_neighborFinset _ _).mp hy⟩
      rw [empty] at mem
      exact mem
  by_contra missing
  let w' : G.neighborSet v := ⟨w,edge⟩
  have missing' : G.commonNeighbors v w = ∅ := Set.not_nonempty_iff_eq_empty.mp missing
  have zero := (emptyIff w').mpr missing'
  have one (x : G.neighborSet v) (ne : x ≠ w') : H.degree x = 1 := by
    have lo : H.degree x ≠ 0 := by
      intro hx
      exact ne (Subtype.ext (at_most_one_missing order unique regular v
        ⟨x.property,(emptyIff x).mp hx⟩ ⟨edge,missing'⟩))
    have hi := atMost x
    omega
  have sum' := H.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w'),zero,Nat.add_zero] at sum'
  have three : (∑ y ∈ Finset.univ.erase w', H.degree y) = 3 := by
    calc
      _ = ∑ _ ∈ Finset.univ.erase w', (1 : ℕ) :=
        Finset.sum_congr rfl (fun y hy => one y (Finset.mem_erase.mp hy).1)
      _ = 3 := by simp [sz]
  omega

omit [Fintype V] in
private theorem triangle_third [DecidableEq V] {t : Finset V} (ht : G.IsNClique 3 t)
    {x y : V} (hx : x ∈ t) (hy : y ∈ t) (ne : x ≠ y) :
    ∃ z ∈ G.commonNeighbors x y, t = {x,y,z} := by
  let r := (t.erase x).erase y
  have yr : y ∈ t.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have card : r.card = 1 := by
    change ((t.erase x).erase y).card = 1
    rw [Finset.card_erase_of_mem yr,Finset.card_erase_of_mem hx,ht.card_eq]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have hmem : z ∈ r := by simp [hz]
  obtain ⟨zny,zt⟩ := Finset.mem_erase.mp hmem
  obtain ⟨znx,zt⟩ := Finset.mem_erase.mp zt
  refine ⟨z,⟨ht.isClique hx zt znx.symm,ht.isClique hy zt zny.symm⟩,?_⟩
  rw [← Finset.insert_erase hx,← Finset.insert_erase yr]
  exact congrArg (insert x ∘ insert y) hz

/-- Every 4-regular simple graph on 14 vertices contains four distinct
vertices in cyclic order. The conclusion records its two length-two paths. -/
theorem four_cycle_at_fourteen (G : SimpleGraph V) (order : Fintype.card V = 14)
    (regular : ∀ v, Nat.card (G.neighborSet v) = 4) :
    ∃ a b x y : V, a ≠ b ∧ x ≠ y ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y := by
  classical
  by_contra absent
  have unique (a b : V) (different : a ≠ b) : (G.commonNeighbors a b).Subsingleton :=
    fun _ hx _ hy => Classical.byContradiction fun ne =>
      absent ⟨a,b,_,_,different,ne,hx.1,hx.2,hy.1,hy.2⟩
  have deg (v : V) : G.degree v = 4 := by
    simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using regular v
  have linear : G.LocallyLinear := by
    refine ⟨?_,?_⟩
    · intro s hs t ht neq x hx y hy
      by_contra xy
      obtain ⟨z,hz,es⟩ := triangle_third hs hx.1 hy.1 xy
      obtain ⟨u,hu,et⟩ := triangle_third ht hx.2 hy.2 xy
      exact neq (es.trans (by rw [unique x y xy hz hu,et]))
    · intro x y h
      obtain ⟨z,zv⟩ := all_edges_triangular order unique deg h
      exact ⟨{x,y,z},SimpleGraph.is3Clique_triple_iff.mpr ⟨h,zv.1,zv.2⟩,by simp,by simp⟩
  have twice := G.sum_degrees_eq_twice_card_edges
  have total : (∑ x, G.degree x) = 56 := by simp [deg,order]
  have triple := linear.card_edgeFinset
  omega

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.four_cycle_at_fourteen

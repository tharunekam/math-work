import Mathlib
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Source: CriticalDegreeBounds.lean

namespace W868.CriticalBlocks

open SimpleGraph
open scoped BigOperators

/-- Degree-sum bounds for a vertex-critical four-colouring obstruction on at
most 28 edges. Equality in the vertex bound forces every degree to be four. -/
theorem degree_bounds {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (four : ∀ x, 4 ≤ Nat.card (G.neighborSet x))
    (edgeBound : Nat.card G.edgeSet ≤ 28) :
    ∃ v : V, (∀ x, Nat.card (G.neighborSet v) ≤ Nat.card (G.neighborSet x)) ∧
      4 ≤ Nat.card (G.neighborSet v) ∧
      Nat.card (G.neighborSet v) * Fintype.card V ≤ 56 ∧
      Fintype.card V ≤ 14 ∧
      (Fintype.card V = 14 → ∀ x, Nat.card (G.neighborSet x) = 4) := by
  classical
  have degree (x : V) : Nat.card (G.neighborSet x) = G.degree x := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have lower (x : V) : 4 ≤ G.degree x := (four x).trans_eq (degree x)
  have edges : G.edgeFinset.card ≤ 28 := by
    simpa only [Nat.card_eq_fintype_card, G.card_edgeSet] using edgeBound
  have sumBound : (∑ x, G.degree x) ≤ 56 := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have least (x : V) : G.degree v ≤ G.degree x := hv ▸ G.minDegree_le_degree x
  have bound : Fintype.card V * G.degree v ≤ 56 := by
    calc
      Fintype.card V * G.degree v = ∑ _ : V, G.degree v := by simp
      _ ≤ ∑ x, G.degree x := Finset.sum_le_sum (fun x _ => least x)
      _ ≤ 56 := sumBound
  have fourBound : Fintype.card V * 4 ≤ 56 :=
    (Nat.mul_le_mul_left _ (lower v)).trans bound
  refine ⟨v, fun x => by simpa only [degree] using least x, four v,
    by simpa only [degree, Nat.mul_comm] using bound, by omega, ?_⟩
  intro n14 x
  rw [degree]
  by_contra neq
  have bigger : 4 < G.degree x := lt_of_le_of_ne (lower x) (fun eq => neq eq.symm)
  have strict : (∑ _ : V, (4 : ℕ)) < ∑ y, G.degree y :=
    Finset.sum_lt_sum (fun y _ => lower y) ⟨x, Finset.mem_univ _, bigger⟩
  have exactSum : (∑ _ : V, (4 : ℕ)) = 56 := by simp [n14]
  omega

end W868.CriticalBlocks


-- Source: CriticalRemainder.lean

namespace W868.CriticalRemainder

open SimpleGraph

/-- In any colouring proper away from one vertex of a non-colourable graph,
the neighbours of that vertex realize every colour. -/
theorem neighbours_use_every_colour {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (hard : ¬ G.Colorable k) (v : V) (c : V → Fin k)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) :
    ∀ a : Fin k, ∃ y, G.Adj v y ∧ c y = a := by
  classical
  intro a
  by_contra missing
  apply hard
  let d (x : V) := if x = v then a else c x
  refine ⟨SimpleGraph.Coloring.mk d ?_⟩
  intro x y xy
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := xy.ne.symm
    simpa [d,hy] using (show a ≠ c y from fun e => missing ⟨y,xy,e.symm⟩)
  · by_cases hy : y = v
    · subst y
      simpa [d,hx] using (show c x ≠ a from fun e => missing ⟨x,xy.symm,e⟩)
    · simpa [d,hx,hy] using off x y hx hy xy

/-- Choose a smallest induced support which cannot be coloured with a given
positive finite palette. All colours then occur around each deleted vertex. -/
theorem exists_critical_remainder_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (bad : ¬ G.Colorable (k + 1)) :
    ∃ s : Finset V, let H := G.induce (s : Set V)
      (¬ H.Colorable (k + 1)) ∧ ∀ v : s, ∃ c : s → Fin (k + 1),
        (∀ x y, x ≠ v → y ≠ v → H.Adj x y → c x ≠ c y) ∧
        (∀ a : Fin (k + 1), ∃ y, H.Adj v y ∧ c y = a) ∧ (k + 1) ≤ Nat.card (H.neighborSet v) := by
  classical
  let P (n : ℕ) := ∃ t : Finset V, t.card = n ∧ ¬ (G.induce (t : Set V)).Colorable (k + 1)
  have start : ∃ n, P n := by
    refine ⟨_,Finset.univ,rfl,?_⟩
    rintro ⟨c⟩
    apply bad
    let lift (x : V) : (Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
    exact ⟨SimpleGraph.Coloring.mk (fun x => c (lift x)) (fun {x y} he =>
      c.valid (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj (lift x) (lift y) from he))⟩
  obtain ⟨s,size,hard⟩ := Nat.find_spec start
  have small {t : Finset V} (less : t.card < s.card) : (G.induce (t : Set V)).Colorable (k + 1) := by
    by_contra h
    exact Nat.find_min start (less.trans_eq size) ⟨t,rfl,h⟩
  let H := G.induce (s : Set V)
  refine ⟨s,hard,?_⟩
  intro v
  let t := s.erase v.val
  obtain ⟨d⟩ := small (Finset.card_erase_lt_of_mem v.property)
  let c (x : s) : Fin (k + 1) := if hx : x.val ∈ t then d ⟨x.val,hx⟩ else 0
  have member (x : s) (ne : x ≠ v) : x.val ∈ t :=
    Finset.mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),x.property⟩
  have off (x y : s) (nx : x ≠ v) (ny : y ≠ v) (xy : H.Adj x y) : c x ≠ c y := by
    have ex := member x nx
    have ey := member y ny
    simpa [c,ex,ey] using
      d.valid (show (G.induce (t : Set V)).Adj ⟨x.val,ex⟩ ⟨y.val,ey⟩ from xy)
  have all := neighbours_use_every_colour H hard v c off
  let atNeighbour (y : H.neighborSet v) := c y.val
  have onto : Function.Surjective atNeighbour := by
    intro a
    obtain ⟨y,edge,colour⟩ := all a
    exact ⟨⟨y,edge⟩,colour⟩
  refine ⟨c,off,all,?_⟩
  change (k + 1) ≤ Nat.card (H.neighborSet v)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective atNeighbour onto


/-- Every non-four-colourable finite graph has an induced non-four-colourable
support for which each one-vertex deletion has a four-colouring. Its four
colour classes are all represented among the deleted vertex's neighbours. -/
theorem exists_critical_remainder {V : Type*} [Fintype V] (G : SimpleGraph V)
    (bad : ¬ G.Colorable 4) :
    ∃ s : Finset V, let H := G.induce (s : Set V)
      (¬ H.Colorable 4) ∧ ∀ v : s, ∃ c : s → Fin 4,
        (∀ x y, x ≠ v → y ≠ v → H.Adj x y → c x ≠ c y) ∧
        (∀ a : Fin 4, ∃ y, H.Adj v y ∧ c y = a) ∧ 4 ≤ Nat.card (H.neighborSet v) :=
  exists_critical_remainder_succ G 3 bad

end W868.CriticalRemainder


-- Source: SquareListExtension.lean

namespace W868.SquareListExtension

universe u
variable {α : Type u}

def HasTwo (L : α → Prop) : Prop := ∃ a b, L a ∧ L b ∧ a ≠ b

def HasThree (L : α → Prop) : Prop :=
  ∃ a b c, L a ∧ L b ∧ L c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem skip_one {L : α → Prop} (h : HasTwo L) (x : α) :
    ∃ a, L a ∧ a ≠ x := by
  obtain ⟨a, b, ha, hb, ab⟩ := h
  by_cases ax : a = x
  · subst x
    exact ⟨b, hb, ab.symm⟩
  · exact ⟨a, ha, ax⟩

private theorem skip_two {L : α → Prop} (h : HasThree L) (x y : α) :
    ∃ a, L a ∧ a ≠ x ∧ a ≠ y := by
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := h
  by_cases ax : a = x
  · subst x
    by_cases by' : b = y
    · subst y
      exact ⟨c, hc, ac.symm, bc.symm⟩
    · exact ⟨b, hb, ab.symm, by'⟩
  · by_cases ay : a = y
    · subst y
      by_cases bx : b = x
      · subst x
        exact ⟨c, hc, bc.symm, ac.symm⟩
      · exact ⟨b, hb, bx, ab.symm⟩
    · exact ⟨a, ha, ax, ay⟩

/-- A proper list-colouring of the four-cycle in cyclic order. -/
structure Square (A B C D : α → Prop) where
  a : α
  b : α
  c : α
  d : α
  inA : A a
  inB : B b
  inC : C c
  inD : D d
  ab : a ≠ b
  bc : b ≠ c
  cd : c ≠ d
  da : d ≠ a

private def Square.rotate {A B C D : α → Prop} (s : Square A B C D) : Square B C D A :=
  ⟨s.b, s.c, s.d, s.a, s.inB, s.inC, s.inD, s.inA, s.bc, s.cd, s.da, s.ab⟩

private theorem forced_inclusion {A B C D : α → Prop}
    (b2 : HasTwo B) (c2 : HasTwo C) (d2 : HasTwo D)
    (fail : ¬ Nonempty (Square A B C D)) : ∀ a, A a → D a := by
  intro a ha
  apply Classical.byContradiction
  intro missing
  obtain ⟨b, hb, ba⟩ := skip_one b2 a
  obtain ⟨c, hc, cb⟩ := skip_one c2 b
  obtain ⟨d, hd, dc⟩ := skip_one d2 c
  exact fail ⟨⟨a, b, c, d, ha, hb, hc, hd, ba.symm, cb.symm, dc.symm,
    fun e => missing (e ▸ hd)⟩⟩

/-- Any four lists containing at least two colours each colour an induced square. -/
theorem colour_square {A B C D : α → Prop} (a2 : HasTwo A) (b2 : HasTwo B)
    (c2 : HasTwo C) (d2 : HasTwo D) : Nonempty (Square A B C D) := by
  apply Classical.byContradiction
  intro fail
  have ad := forced_inclusion b2 c2 d2 fail
  have dc := forced_inclusion a2 b2 c2 (fun ⟨s⟩ => fail ⟨s.rotate⟩)
  have cb := forced_inclusion d2 a2 b2 (fun ⟨s⟩ => fail ⟨s.rotate.rotate⟩)
  obtain ⟨a, b, ha, hb, ab⟩ := a2
  exact fail ⟨⟨a, b, a, b, ha, cb _ (dc _ (ad _ hb)), dc _ (ad _ ha), ad _ hb,
    ab, ab.symm, ab, ab.symm⟩⟩

/-- Add the diagonal between the first and third vertices. Lists of sizes
at least three there and at least two at the other two vertices suffice. -/
theorem colour_diamond {A B C D : α → Prop} (a3 : HasThree A) (b2 : HasTwo B)
    (c3 : HasThree C) (d2 : HasTwo D) : ∃ s : Square A B C D, s.a ≠ s.c := by
  by_cases sub : ∀ a, A a → B a
  · obtain ⟨d, _, hd, _, _⟩ := d2
    obtain ⟨a, ha, ad, _⟩ := skip_two a3 d d
    obtain ⟨c, hc, ca, cd⟩ := skip_two c3 a d
    obtain ⟨b, hb, ba, bc⟩ := skip_two a3 a c
    exact ⟨⟨a, b, c, d, ha, sub b hb, hc, hd, ba.symm, bc, cd, ad.symm⟩, ca.symm⟩
  · have gap : ∃ a, A a ∧ ¬ B a := by
      apply Classical.byContradiction
      intro no
      apply sub
      intro a ha
      apply Classical.byContradiction
      exact fun hb => no ⟨a, ha, hb⟩
    obtain ⟨a, ha, outside⟩ := gap
    obtain ⟨d, hd, da⟩ := skip_one d2 a
    obtain ⟨c, hc, ca, cd⟩ := skip_two c3 a d
    obtain ⟨b, hb, bc⟩ := skip_one b2 c
    exact ⟨⟨a, b, c, d, ha, hb, hc, hd, (fun e => outside (e.symm ▸ hb)), bc, cd, da⟩,
      ca.symm⟩

end W868.SquareListExtension


-- Source: FourCycleAtFourteen.lean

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


-- Source: FourteenColourExtension.lean

namespace W868.CriticalBlocks
open SimpleGraph Finset W868.SquareListExtension
variable {V : Type*} [Fintype V]

private noncomputable def available (G : SimpleGraph V) (U : Finset V) (c : V → Fin 4) (x : V) : Finset (Fin 4) := by
  classical
  exact (((G.neighborFinset x) \ U).image c)ᶜ

private theorem enough_colours (G : SimpleGraph V) (U : Finset V) (c : V → Fin 4)
    (x : V) (cap : Nat.card (G.neighborSet x) ≤ 4) (S : Finset V)
    (inside : S ⊆ U) (neighbors : ∀ y ∈ S, G.Adj x y) : S.card ≤ (available G U c x).card := by
  classical
  let N := G.neighborFinset x
  have hn : N.card ≤ 4 := by
    simpa only [N, G.card_neighborFinset_eq_degree, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using cap
  have hs : S ⊆ U ∩ N := by
    intro y hy
    exact Finset.mem_inter.mpr ⟨inside hy, (G.mem_neighborFinset _ _).mpr (neighbors y hy)⟩
  have bound := Finset.card_le_card hs
  have sub : (U ∩ N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
  have diff := Finset.card_sdiff (s := U) (t := N)
  have imageBound : ((N \ U).image c).card ≤ (N \ U).card := Finset.card_image_le
  change S.card ≤ (((N \ U).image c)ᶜ).card
  rw [Finset.card_compl, Fintype.card_fin]
  omega

private theorem glue_square (G : SimpleGraph V) (t : Fin 4 ↪ V) (c : V → Fin 4) (p : Fin 4 → Fin 4)
    (off : ∀ x y, x ≠ t 0 → y ≠ t 0 → G.Adj x y → c x ≠ c y)
    (pal : ∀ i, p i ∈ available G (Finset.univ.map t) c (t i))
    (valid : ∀ i j, G.Adj (t i) (t j) → p i ≠ p j) : G.Colorable 4 := by
  classical
  let U : Finset V := Finset.univ.map t
  have mem (i : Fin 4) : t i ∈ U := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have index {x : V} (h : x ∈ U) : ∃ i, t i = x := by
    obtain ⟨i, _, e⟩ := Finset.mem_map.mp h
    exact ⟨i,e⟩
  let d (x : V) : Fin 4 := if h : x ∈ U then p (Classical.choose (index h)) else c x
  have assigned (i) : d (t i) = p i := by
    simp [d, mem i]
  have cross (i) {y : V} (hy : y ∉ U) (edge : G.Adj (t i) y) : p i ≠ c y := by
    intro eq
    have h := pal i
    change p i ∈ (((G.neighborFinset (t i) \ U).image c)ᶜ) at h
    exact (Finset.mem_compl.mp h) (Finset.mem_image.mpr ⟨y,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hy⟩,eq.symm⟩)
  refine ⟨SimpleGraph.Coloring.mk d ?_⟩
  intro x y edge
  by_cases hx : x ∈ U
  · obtain ⟨i,rfl⟩ := index hx
    by_cases hy : y ∈ U
    · obtain ⟨j,rfl⟩ := index hy
      simpa only [assigned] using valid i j edge
    · rw [assigned, show d y = c y by simp [d,hy]]
      exact cross i hy edge
  · by_cases hy : y ∈ U
    · obtain ⟨j,rfl⟩ := index hy
      rw [assigned, show d x = c x by simp [d,hx]]
      exact (cross j hx edge.symm).symm
    · rw [show d x = c x by simp [d,hx], show d y = c y by simp [d,hy]]
      exact off x y (fun e => hx (e.symm ▸ mem 0)) (fun e => hy (e.symm ▸ mem 0)) edge

private theorem paint_square (G : SimpleGraph V) (t : Fin 4 ↪ V)
    (cap : ∀ i : Fin 4, Nat.card (G.neighborSet (t i)) ≤ 4) (e01 : G.Adj (t 0) (t 1))
    (e12 : G.Adj (t 1) (t 2)) (e23 : G.Adj (t 2) (t 3)) (e30 : G.Adj (t 3) (t 0))
    (miss : ¬ G.Adj (t 1) (t 3)) (c : V → Fin 4)
    (off : ∀ x y, x ≠ t 0 → y ≠ t 0 → G.Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  let U : Finset V := Finset.univ.map t
  let L (i : Fin 4) (z : Fin 4) := z ∈ available G U c (t i)
  have mem (i : Fin 4) : t i ∈ U := Finset.mem_map.mpr ⟨i, Finset.mem_univ i,rfl⟩
  have two (i j k : Fin 4) (jk : j ≠ k) (a : G.Adj (t i) (t j)) (b : G.Adj (t i) (t k)) : HasTwo (L i) := by
    have vjk := (show t j ≠ t k from fun e => jk (t.injective e))
    apply Finset.one_lt_card_iff.mp
    have h := enough_colours G U c (t i) (cap i) {t j,t k}
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mem _) (by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact a
        · exact b)
    rw [Finset.card_pair vjk] at h
    omega
  have three (i j k m : Fin 4) (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m)
      (a : G.Adj (t i) (t j)) (b : G.Adj (t i) (t k)) (d : G.Adj (t i) (t m)) : HasThree (L i) := by
    have vjk : t j ≠ t k := fun e => jk (t.injective e)
    have vjm : t j ≠ t m := fun e => jm (t.injective e)
    have vkm : t k ≠ t m := fun e => km (t.injective e)
    apply Finset.two_lt_card_iff.mp
    have h := enough_colours G U c (t i) (cap i) {t j,t k,t m}
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mem _) (by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact a
        · exact b
        · exact d)
    have sz : ({t j,t k,t m} : Finset V).card = 3 := by simp [vjk,vjm,vkm]
    rw [sz] at h
    omega
  have b2 := two 1 0 2 (by decide) e01.symm e12
  have d2 := two 3 2 0 (by decide) e23.symm e30
  have squares : ∃ s : Square (L 0) (L 1) (L 2) (L 3), G.Adj (t 0) (t 2) → s.a ≠ s.c := by
    by_cases diag : G.Adj (t 0) (t 2)
    · obtain ⟨s, ac⟩ := colour_diamond
        (three 0 1 2 3 (by decide) (by decide) (by decide) e01 diag e30.symm) b2
        (three 2 0 1 3 (by decide) (by decide) (by decide) diag.symm e12.symm e23) d2
      exact ⟨s,fun _ => ac⟩
    · obtain ⟨s⟩ := colour_square (two 0 1 3 (by decide) e01 e30.symm) b2
        (two 2 1 3 (by decide) e12.symm e23) d2
      exact ⟨s,fun e => (diag e).elim⟩
  obtain ⟨s,ac⟩ := squares
  let p : Fin 4 → Fin 4 := ![s.a,s.b,s.c,s.d]
  apply glue_square G t c p off
  · intro i
    fin_cases i <;> first | exact s.inA | exact s.inB | exact s.inC | exact s.inD
  · intro i j e
    fin_cases i <;> fin_cases j <;>
      first | exact (e.ne rfl).elim | exact s.ab | exact s.ab.symm | exact s.bc | exact s.bc.symm
            | exact s.cd | exact s.cd.symm | exact s.da | exact s.da.symm | exact ac e
            | exact (ac e.symm).symm | exact (miss e).elim | exact (miss e.symm).elim

private def embedFour (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Fin 4 ↪ V := by
  refine ⟨![a,b,c,d],?_⟩
  intro i j e
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (ab e).elim | exact (ac e).elim | exact (ad e).elim | exact (bc e).elim
          | exact (bd e).elim | exact (cd e).elim | exact (ab e.symm).elim | exact (ac e.symm).elim
          | exact (ad e.symm).elim | exact (bc e.symm).elim | exact (bd e.symm).elim | exact (cd e.symm).elim

omit [Fintype V] in
private theorem missing_diagonal (G : SimpleGraph V) (free : G.CliqueFree 4) (t : Fin 4 ↪ V)
    (ab : G.Adj (t 0) (t 1)) (bc : G.Adj (t 1) (t 2)) (cd : G.Adj (t 2) (t 3))
    (da : G.Adj (t 3) (t 0)) (bd : G.Adj (t 1) (t 3)) : ¬ G.Adj (t 0) (t 2) := by
  classical
  intro ac
  apply free (Finset.univ.map t)
  refine ⟨?_, by simp⟩
  intro x hx y hy diff
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  fin_cases i <;> fin_cases j <;>
    first | exact (diff rfl).elim | exact ab | exact bc | exact cd | exact da | exact ac | exact bd
          | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm | exact ac.symm | exact bd.symm

/-- A four-cycle of low-degree vertices can be colored after its complement.
Consequently each four-cycle in a vertex-critical five-chromatic graph without
a four-clique must contain a vertex of degree at least five. -/
theorem colour_of_low_degree_four_cycle (G : SimpleGraph V) (free : G.CliqueFree 4)
    (t : Fin 4 ↪ V) (a : G.Adj (t 0) (t 1)) (b : G.Adj (t 1) (t 2))
    (c : G.Adj (t 2) (t 3)) (d : G.Adj (t 3) (t 0))
    (cap : ∀ i : Fin 4, Nat.card (G.neighborSet (t i)) ≤ 4)
    (deleted : ∀ v : V, ∃ f : V → Fin 4,
      ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) : G.Colorable 4 := by
  classical
  by_cases diagonal : G.Adj (t 1) (t 3)
  · have missing := missing_diagonal G free t a b c d diagonal
    let q := embedFour (t 1) (t 2) (t 3) (t 0)
      (t.injective.ne (by decide)) (t.injective.ne (by decide)) (t.injective.ne (by decide))
      (t.injective.ne (by decide)) (t.injective.ne (by decide)) (t.injective.ne (by decide))
    have qcap (i : Fin 4) : Nat.card (G.neighborSet (q i)) ≤ 4 := by
      fin_cases i <;> first | exact cap 0 | exact cap 1 | exact cap 2 | exact cap 3
    obtain ⟨f,off⟩ := deleted (t 1)
    exact paint_square G q qcap b c d a (fun e => missing e.symm) f off
  · obtain ⟨f,off⟩ := deleted (t 0)
    exact paint_square G t cap a b c d diagonal f off

/-- No vertex-critical non-four-colourable four-clique-free graph of order fourteen can be four-regular. -/
theorem four_colour_at_fourteen (G : SimpleGraph V) (n14 : Fintype.card V = 14)
    (regular : ∀ x, Nat.card (G.neighborSet x) = 4) (free : G.CliqueFree 4)
    (deleted : ∀ v : V, ∃ c : V → Fin 4, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  obtain ⟨a,b,x,y,ab,xy,ax,bx,ay,by'⟩ := four_cycle_at_fourteen G n14 regular
  let t := embedFour a x b y ax.ne ab ay.ne bx.ne.symm xy by'.ne
  exact colour_of_low_degree_four_cycle G free t ax bx.symm by' ay.symm
    (fun i => (regular (t i)).le) deleted


end W868.CriticalBlocks


-- Source: CriticalSupportBound.lean

namespace W868.CriticalBlocks

open SimpleGraph

/-- A failure of four-colourability on at most 28 edges has an induced
critical support on at most thirteen vertices. The chosen vertex has minimum
degree, and all four colours occur among its neighbours in every proper
colouring of the corresponding deletion. -/
theorem exists_critical_support_le_thirteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (free : G.CliqueFree 4) (edges : Nat.card G.edgeSet ≤ 28) (bad : ¬ G.Colorable 4) :
    ∃ s : Finset V, let H := G.induce (s : Set V)
      H.CliqueFree 4 ∧ Nat.card H.edgeSet ≤ 28 ∧ Fintype.card s ≤ 13 ∧ ¬ H.Colorable 4 ∧
      (∀ w : s, ∃ c : s → Fin 4,
        (∀ x y, x ≠ w → y ≠ w → H.Adj x y → c x ≠ c y) ∧
        (∀ a : Fin 4, ∃ y, H.Adj w y ∧ c y = a) ∧ 4 ≤ Nat.card (H.neighborSet w)) ∧
      ∃ v : s, (∀ x, Nat.card (H.neighborSet v) ≤ Nat.card (H.neighborSet x)) ∧
        Nat.card (H.neighborSet v) * Fintype.card s ≤ 56 := by
  classical
  obtain ⟨s,hard,deletions⟩ := CriticalRemainder.exists_critical_remainder G bad
  let H := G.induce (s : Set V)
  have embed : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have subfree : H.CliqueFree 4 := (G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn
  have small : Nat.card H.edgeSet ≤ 28 :=
    (Nat.card_le_card_of_injective _ embed.mapEdgeSet.injective).trans edges
  let _ : Nonempty s := by
    by_contra empty
    let _ : IsEmpty s := not_nonempty_iff.mp empty
    exact hard (SimpleGraph.Colorable.of_isEmpty 4)
  have four (x : s) : 4 ≤ Nat.card (H.neighborSet x) := by
    obtain ⟨_,_,_,deg⟩ := deletions x
    exact deg
  obtain ⟨v,least,_,product,nBound,regular⟩ := degree_bounds H four small
  have ne : Fintype.card s ≠ 14 := by
    intro eq
    apply hard
    apply four_colour_at_fourteen H eq (regular eq) subfree
    intro x
    obtain ⟨c,off,_,_⟩ := deletions x
    exact ⟨c,off⟩
  have supportSize : Fintype.card s ≤ 14 := nBound
  exact ⟨s,subfree,small,by omega,hard,deletions,v,least,product⟩

end W868.CriticalBlocks


-- Source: ThirteenIndependentFour.lean

namespace W868.ThirteenIndependent

open SimpleGraph Finset
open scoped BigOperators

private theorem clique_bound {X : Type*} (G : SimpleGraph X) (free : G.CliqueFree 4)
    (S : Finset X) (complete : G.IsClique (S : Set X)) : S.card ≤ 3 := by
  by_contra big
  obtain ⟨T,inc,card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
  exact free T ⟨fun _ hi _ hj ne => complete (inc hi) (inc hj) ne,card⟩

private theorem forbid_four {X : Type*} (G : SimpleGraph X) (free : G.CliqueFree 4)
    (a b c d : X) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → X := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f, SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f,fun h => linked _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

private theorem far_bound {X : Type*} (G : SimpleGraph X)
    (free : G.CliqueFree 4) (small : Gᶜ.CliqueFree 4) {a b : X} (ab : Gᶜ.Adj a b)
    (S : Finset X) (far : ∀ x ∈ S, Gᶜ.Adj a x ∧ Gᶜ.Adj b x) : S.card ≤ 3 := by
  apply clique_bound G free S
  intro x hx y hy ne
  by_contra notEdge
  have xy : Gᶜ.Adj x y := ⟨ne,notEdge⟩
  exact forbid_four Gᶜ small _ _ _ _ ab (far x hx).1 (far y hy).1 (far x hx).2 (far y hy).2 xy

/-- In a four-clique-free graph on thirteen vertices with at most 28 edges
and minimum degree at least four, an independent four-set always exists. -/
theorem independent_four {X : Type*} [Fintype X] (G : SimpleGraph X)
    (order : Fintype.card X = 13) (free : G.CliqueFree 4)
    (low : ∀ x, 4 ≤ Nat.card (G.neighborSet x)) (cap : Nat.card G.edgeSet ≤ 28) :
    ∃ S : Finset X, S.card=4 ∧ ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y := by
  classical
  have concl (bad : ¬Gᶜ.CliqueFree 4) :
      ∃ S : Finset X, S.card=4 ∧ ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y := by
    obtain ⟨S,hS⟩ := Classical.not_forall.mp bad
    have clique : Gᶜ.IsNClique 4 S := Classical.byContradiction hS
    exact ⟨S,clique.2,fun x hx y hy adj => (clique.1 hx hy adj.ne).2 adj⟩
  apply concl
  intro small
  let : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,_,bound,cost,_,_⟩ := W868.CriticalBlocks.degree_bounds G low cap
  rw [order] at cost
  have dv : (G.neighborFinset v).card=4 := by
    rw [G.card_neighborFinset_eq_degree]
    have e : Nat.card (G.neighborSet v)=G.degree v := by
      rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    omega
  let A := G.neighborFinset v
  let B := (Finset.univ.erase v) \ A
  have neigh (z : X) : z ∈ A ↔ G.Adj v z := G.mem_neighborFinset _ _
  have inc : A ⊆ Finset.univ.erase v := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨((neigh z).mp hz).ne.symm,Finset.mem_univ _⟩
  have sizeB : B.card=8 := by
    have counts := Finset.card_sdiff_add_card_eq_card inc
    change B.card + A.card = _ at counts
    have erased : (Finset.univ.erase v).card=12 := by simp [Finset.card_erase_of_mem,order]
    change A.card=4 at dv
    omega
  have member (z : X) (hz : z ∈ B) : Gᶜ.Adj v z := by
    obtain ⟨off,non⟩ := Finset.mem_sdiff.mp hz
    exact ⟨(Finset.mem_erase.mp off).1.symm,fun e => non ((neigh z).mpr e)⟩
  have excludes (z : X) (hz : z ∈ A) : z ∉ B := fun here => (Finset.mem_sdiff.mp here).2 hz
  have pair : ∃ x ∈ A, ∃ y ∈ A, Gᶜ.Adj x y := by
    by_contra none
    have cl : G.IsClique (A : Set X) := by
      intro x hx y hy ne
      exact Classical.byContradiction (fun h => none ⟨x,hx,y,hy,ne,h⟩)
    have := clique_bound G free A cl
    change A.card=4 at dv
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := pair
  let T := B.filter fun w => G.Adj x w ∨ G.Adj y w
  have many : 5≤T.card := by
    have few : (B \ T).card ≤ 3 := far_bound G free small xy _ (by
      intro z hz
      obtain ⟨inB,out⟩ := Finset.mem_sdiff.mp hz
      have missing : ¬(G.Adj x z ∨ G.Adj y z) := fun h => out (Finset.mem_filter.mpr ⟨inB,h⟩)
      exact ⟨⟨fun eq => excludes x hx (eq ▸ inB),fun e => missing (Or.inl e)⟩,
        ⟨fun eq => excludes y hy (eq ▸ inB),fun e => missing (Or.inr e)⟩⟩)
    have sum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B : T ⊆ B)
    change (B \ T).card + T.card = B.card at sum
    omega
  have heavy (w : X) (hw : w ∈ T) : 5 ≤ G.degree w := by
    obtain ⟨inB,touch⟩ := Finset.mem_filter.mp hw
    let D := B.filter (G.Adj w)
    have sub : D ⊆ B.erase w := by
      intro z hz
      obtain ⟨mem,adj⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨adj.ne.symm,mem⟩
    have few : (B.erase w \ D).card ≤ 3 := far_bound G free small (member w inB) _ (by
      intro z hz
      obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp inside
      exact ⟨member z mem,⟨diff.symm,fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩)⟩⟩)
    have counts := Finset.card_sdiff_add_card_eq_card sub
    have size : (B.erase w).card=7 := by rw [Finset.card_erase_of_mem inB,sizeB]
    have fourD : 4 ≤ D.card := by omega
    have extra : ∃ u, u ∉ B ∧ G.Adj w u := by
      rcases touch with h | h
      · exact ⟨x,excludes x hx,h.symm⟩
      · exact ⟨y,excludes y hy,h.symm⟩
    obtain ⟨u,notB,adj⟩ := extra
    have notD : u ∉ D := fun hu => notB (Finset.mem_filter.mp hu).1
    have incN : insert u D ⊆ G.neighborFinset w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (G.mem_neighborFinset _ _).mpr adj
      · exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2
    have hcard := Finset.card_le_card incN
    rw [Finset.card_insert_of_notMem notD,G.card_neighborFinset_eq_degree] at hcard
    omega
  have boundSum : (∑ z, (4 + if z ∈ T then 1 else 0 : Nat)) ≤ ∑ z, G.degree z := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : z ∈ T
    · simpa [hz] using heavy z hz
    · simpa [hz,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using low z
  have eval : (∑ z, (4 + if z ∈ T then 1 else 0 : Nat)) = 52 + T.card := by
    simp [Finset.sum_add_distrib,order]
  have edges : G.edgeFinset.card ≤ 28 := by simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using cap
  rw [eval,G.sum_degrees_eq_twice_card_edges] at boundSum
  omega

end W868.ThirteenIndependent


-- Source: NineCoverReduction.lean

namespace W868.NineCover

open SimpleGraph
universe u

def HasCover {X : Type u} (G : SimpleGraph X) (n : Nat) : Prop :=
  ∃ C : Finset X, C.card ≤ n ∧ ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C

private theorem cover_of_stable {X : Type u} [Fintype X] (G : SimpleGraph X) (S : Finset X)
    (size : Fintype.card X ≤ S.card + 9) (stable : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    HasCover G 9 := by
  classical
  refine ⟨Sᶜ,?_,?_⟩
  · rw [Finset.card_compl]
    omega
  · intro x y adj
    by_cases mem : x ∈ S
    · exact Or.inr (Finset.mem_compl.mpr (fun hy => stable x mem y hy adj))
    · exact Or.inl (Finset.mem_compl.mpr mem)

theorem cover_through_twelve {X : Type u} [Fintype X] (G : SimpleGraph X)
    (order : Fintype.card X ≤ 12) (v : X) (c : X → Fin 4)
    (valid : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) : HasCover G 9 := by
  classical
  by_cases tiny : Fintype.card X ≤ 9
  · exact ⟨Finset.univ,by simpa using tiny,fun x _ _ => Or.inl (Finset.mem_univ x)⟩
  let U := Finset.univ.erase v
  have hU : U.card=Fintype.card X-1 := by simp [U,Finset.card_erase_of_mem]
  have large : (Finset.univ : Finset (Fin 4)).card * 2 < U.card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=c) (fun x (_ : x ∈ U) => Finset.mem_univ (c x)) large
  let S := U.filter fun x => c x = i
  change 2 < S.card at hi
  apply cover_of_stable G S (by omega)
  intro x hx y hy adj
  obtain ⟨xU,xc⟩ := Finset.mem_filter.mp hx
  obtain ⟨yU,yc⟩ := Finset.mem_filter.mp hy
  exact valid x y (Finset.mem_erase.mp xU).1 (Finset.mem_erase.mp yU).1 adj (xc.trans yc.symm)

/-- Checking all obstructions with a nine-vertex cover suffices for the
unrestricted 28-edge lower bound on finite graphs. -/
theorem four_colour_of_cover_nine
    (bounded : ∀ {Y : Type u} [Fintype Y] (H : SimpleGraph Y), H.CliqueFree 4 →
      Nat.card H.edgeSet ≤ 28 → HasCover H 9 → H.Colorable 4)
    {X : Type u} [Fintype X] (G : SimpleGraph X) (free : G.CliqueFree 4)
    (cap : Nat.card G.edgeSet ≤ 28) : G.Colorable 4 := by
  classical
  by_contra hard
  obtain ⟨S,noK,cost,size,bad,deletions,v,_,_⟩ :=
    W868.CriticalBlocks.exists_critical_support_le_thirteen G free cap hard
  let H := G.induce (S : Set X)
  apply bad
  apply bounded H noK cost
  by_cases h12 : Fintype.card S ≤ 12
  · obtain ⟨c,off,_⟩ := deletions v
    exact cover_through_twelve H h12 v c off
  · have h13 : Fintype.card S = 13 := by omega
    have low (x : S) : 4 ≤ Nat.card (H.neighborSet x) := by
      obtain ⟨_,_,_,deg⟩ := deletions x
      exact deg
    obtain ⟨T,card,stable⟩ := W868.ThirteenIndependent.independent_four H h13 noK low cost
    have fits : Fintype.card S ≤ T.card+9 := by simpa only [h13,card] using (show (13 : Nat) ≤ 4+9 from by decide)
    exact cover_of_stable H T fits stable

end W868.NineCover


-- Source: IndependentDeletion.lean

public section

namespace W868.IndependentDeletion

open SimpleGraph Finset

/-- Edges on the complement and the incidence stars of independent vertices
form pairwise disjoint subsets of the original edge set. -/
theorem edge_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    S.sum (fun v => G.degree v) + (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  let T : Set V := (S : Set V)ᶜ
  let A := S.biUnion (fun v => G.incidenceFinset v)
  let B := G.edgeFinset ∩ T.toFinset.sym2
  have stars : (S : Set V).PairwiseDisjoint (fun v => G.incidenceFinset v) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact indep x hx y hy (G.adj_of_mem_incidenceSet ne (by simpa using he) (by simpa using hf))
  have aCard : A.card = S.sum (fun v => G.degree v) := by
    simpa [A] using Finset.card_biUnion stars
  have bCard : B.card = (G.induce T).edgeFinset.card := by
    change (G.edgeFinset ∩ T.toFinset.sym2).card = _
    rw [← SimpleGraph.map_edgeFinset_induce (G := G) (s := T), Finset.card_map]
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e he hb
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp he
    have hve' : e ∈ G.incidenceSet v := by simpa using hve
    have outside := Finset.mem_sym2_iff.mp (Finset.mem_inter.mp hb).2 v hve'.2
    exact (show v ∉ S by simpa [T] using outside) hv
  have sub : A ∪ B ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with ha | hb
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ha
      exact G.incidenceFinset_subset v hv
    · exact (Finset.mem_inter.mp hb).1
  calc
    S.sum (fun v => G.degree v) + (G.induce (S : Set V)ᶜ).edgeFinset.card =
      A.card + B.card := by rw [aCard, bCard]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint apart).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card sub

/-- One fresh color suffices to restore an independent vertex set. -/
theorem colorable_succ {V : Type*} (G : SimpleGraph V) (S : Set V) {n : ℕ}
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) (colored : (G.induce Sᶜ).Colorable n) :
    G.Colorable (n + 1) := by
  classical
  obtain ⟨c⟩ := colored
  let f : V → Fin (n + 1) := fun x =>
    if hx : x ∈ S then Fin.last n else (c ⟨x, hx⟩).castSucc
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact (indep _ hx _ hy hxy).elim
  · simpa [f,hx,hy] using (Fin.castSucc_ne_last (c ⟨y,hy⟩)).symm
  · simp [f, hx, hy]
  · have h := c.valid (show (G.induce Sᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
    simpa [f, hx, hy] using h

/-- Reduction of the independent-set cut to three-colorability of the
induced complement with its checked eight-edge budget. -/
theorem colorable_four_of_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) (five : 5 ≤ S.card)
    (minimum : ∀ x ∈ S, 4 ≤ G.degree x) (budget : G.edgeFinset.card ≤ 28)
    (small : (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ 8 →
      (G.induce (S : Set V)ᶜ).Colorable 3) : G.Colorable 4 := by
  have lb : 4 * S.card ≤ S.sum (fun v => G.degree v) := by
    calc
      4 * S.card = S.sum (fun _ => 4) := by simp [Nat.mul_comm]
      _ ≤ S.sum (fun v => G.degree v) := Finset.sum_le_sum minimum
  have edges := edge_budget G S indep
  have rest : (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ 8 := by omega
  exact colorable_succ G (S : Set V) indep (small rest)

end W868.IndependentDeletion



-- Source: NineCoreAttachments.lean

namespace W868.NineCover

open SimpleGraph
open scoped BigOperators

def Admissible (K : SimpleGraph (Fin 9)) (N : Finset (Fin 9)) : Prop :=
  ∀ i ∈ N, ∀ j ∈ N, ∀ k ∈ N, K.Adj i j → K.Adj i k → K.Adj j k → False

/-- The exact finite problem consumed by the catalogue search. Every list
entry is one independent attachment; its cardinal is the number of edges
charged for that vertex. Repeated neighbourhoods are allowed. -/
def PositiveNine : Prop :=
  ∀ (K : SimpleGraph (Fin 9)) (L : List (Finset (Fin 9))), K.CliqueFree 4 →
    (∀ N ∈ L, Admissible K N) → Nat.card K.edgeSet + (L.map Finset.card).sum ≤ 28 →
    ∃ f : Fin 9 → Fin 4, (∀ i j, K.Adj i j → f i ≠ f j) ∧
      ∀ N ∈ L, ∃ c : Fin 4, ∀ i ∈ N, f i ≠ c

private theorem forbidden {X : Type*} (G : SimpleGraph X) (free : G.CliqueFree 4)
    (a b c d : X) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → X := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f,SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f,fun h => linked _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

theorem colour_of_positive_nine (verified : PositiveNine) {X : Type*} [Fintype X]
    (G : SimpleGraph X) (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet≤28)
    (covered : HasCover G 9) : G.Colorable 4 := by
  classical
  obtain ⟨C,small,cover⟩ := covered
  let D := Cᶜ
  have outside (a : D) : a.val ∉ C := Finset.mem_compl.mp a.property
  let H := G.induce (C : Set X)
  let idx : C ↪ Fin 9 := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb (by simpa using small))
  let K := H.map idx
  have rel (i j : C) : K.Adj (idx i) (idx j) ↔ G.Adj i.val j.val := SimpleGraph.map_adj_apply
  have clear : K.CliqueFree 4 := by
    intro T cl
    obtain ⟨U,hu,_⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1<4)).mp cl
    exact ((G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn) U hu
  let endpoints (a : D) : G.neighborSet a.val ↪ C :=
    ⟨fun w => ⟨w.val,(cover a.val w.val w.property).resolve_left (outside a)⟩,
     fun u v h => Subtype.ext (show u.val=v.val from congrArg (fun t : C => t.val) h)⟩
  let into (a : D) := (endpoints a).trans idx
  let N (a : D) : Finset (Fin 9) := Finset.univ.map (into a)
  let L := (Finset.univ : Finset D).toList.map N
  have listed (a : D) : N a ∈ L := List.mem_map.mpr ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),rfl⟩
  have count (a : D) : (N a).card = G.degree a.val := by
    simp only [N,Finset.card_map,Finset.card_univ,G.card_neighborSet_eq_degree]
  have incidence : (L.map Finset.card).sum = D.sum (fun x => G.degree x) := by
    simp only [L,List.map_map,Finset.sum_map_toList,Function.comp_def,count]
    exact Finset.sum_coe_sort D (fun x => G.degree x)
  have independent : ∀ a ∈ D, ∀ b ∈ D, ¬G.Adj a b := by
    intro a ha b hb ab
    exact (cover a b ab).elim (Finset.mem_compl.mp ha) (Finset.mem_compl.mp hb)
  have edgeBudget := W868.IndependentDeletion.edge_budget G D independent
  have sameSet : (D : Set X)ᶜ = (C : Set X) := by
    ext x
    simp [D]
  have sameNat := congrArg (fun S : Set X => Nat.card (G.induce S).edgeSet) sameSet
  have sameEdges : (G.induce (D : Set X)ᶜ).edgeFinset.card = H.edgeFinset.card := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,H] using sameNat
  have standard : D.sum (fun x => G.degree x) + H.edgeFinset.card ≤ G.edgeFinset.card := by
    rw [←sameEdges]
    exact edgeBudget
  have charged : Nat.card K.edgeSet + (L.map Finset.card).sum ≤ 28 := by
    have ek : Nat.card K.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card,K.card_edgeSet]
      exact SimpleGraph.card_edgeFinset_map idx H
    have size : G.edgeFinset.card≤28 := by simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using cap
    rw [ek,incidence]
    omega
  have good (M : Finset (Fin 9)) (hm : M ∈ L) : Admissible K M := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    intro i hi j hj l hl ij il jl
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hl
    exact forbidden G free a.val u.val v.val w.val u.property v.property w.property
      ((rel _ _).mp ij) ((rel _ _).mp il) ((rel _ _).mp jl)
  obtain ⟨f,proper,spare⟩ := verified K L clear good charged
  let g (a : D) : Fin 4 := Classical.choose (spare (N a) (listed a))
  have crossing (a : D) (w : C) (aw : G.Adj a.val w.val) : f (idx w) ≠ g a := by
    apply Classical.choose_spec (spare (N a) (listed a))
    exact Finset.mem_map.mpr ⟨⟨w.val,aw⟩,Finset.mem_univ _,rfl⟩
  let paint (x : X) : Fin 4 := if h : x ∈ C then f (idx ⟨x,h⟩) else g ⟨x,Finset.mem_compl.mpr h⟩
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro x y adj
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simpa [paint,hx,hy] using proper (idx ⟨x,hx⟩) (idx ⟨y,hy⟩) ((rel _ _).mpr adj)
  · simpa [paint,hx,hy] using crossing ⟨y,Finset.mem_compl.mpr hy⟩ ⟨x,hx⟩ adj.symm
  · have different := crossing ⟨x,Finset.mem_compl.mpr hx⟩ ⟨y,hy⟩ adj
    simpa [paint,hx,hy] using (Ne.symm different)
  · exact False.elim ((cover x y adj).elim hx hy)

theorem four_colour_of_positive_nine (verified : PositiveNine) {X : Type*} [Fintype X]
    (G : SimpleGraph X) (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28) :
    G.Colorable 4 :=
  four_colour_of_cover_nine (fun H => colour_of_positive_nine verified H) G free cap

end W868.NineCover


-- Source: CoverSearchSound.lean

namespace W868.CoverSearch

universe u v

/-- The indicated pool contains a colouring that survives every allowed
list of attachments within the edge budget. -/
def SafePool {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget : Nat) : Prop :=
  ∀ xs : List A, (xs.map cost).sum ≤ budget → ∃ c, pool c ∧ ∀ s ∈ xs, ¬blocks s c

/-- A node chooses a proper colouring still compatible with all previously
accounted-for attachments. Every attachment that blocks this colouring
leads to a cheaper remaining instance. A dominating replacement may
remove additional colourings while charging a smaller cost. -/
theorem pivot {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (replace : A → A)
    (price : ∀ s, blocks s c → cost s ≤ budget → cost (replace s) ≤ cost s)
    (stronger : ∀ s, blocks s c → cost s ≤ budget → ∀ t, blocks s t → blocks (replace s) t)
    (branches : ∀ s, blocks s c → cost s ≤ budget →
      SafePool cost blocks (fun t => pool t ∧ ¬blocks (replace s) t) (budget-cost (replace s))) :
    SafePool cost blocks pool budget := by
  intro xs fits
  by_cases clean : ∀ s ∈ xs, ¬blocks s c
  · exact ⟨c,member,clean⟩
  · obtain ⟨s,proof⟩ := Classical.not_forall.mp clean
    have inside : s ∈ xs := Classical.byContradiction (fun no => proof (fun h => False.elim (no h)))
    have hit : blocks s c := Classical.byContradiction (fun no => proof (fun _ => no))
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits
    have affordable : cost s ≤ budget := by omega
    have cheaper := price s hit affordable
    have left : ((pre++post).map cost).sum ≤ budget - cost (replace s) := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool,miss⟩,other⟩ := branches s hit affordable (pre++post) left
    refine ⟨d,inPool,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with before | tail
    · exact other t (List.mem_append_left _ before)
    · rcases List.mem_cons.mp tail with eq | after
      · exact fun h => miss (stronger s hit affordable d (by simpa only [eq] using h))
      · exact other t (List.mem_append_right _ after)

/-- If every attachment that blocks the chosen colouring already exceeds
the residual edge budget, the node closes immediately. -/
theorem terminal {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (expensive : ∀ s, blocks s c → budget < cost s) : SafePool cost blocks pool budget := by
  apply pivot c member id
  · exact fun _ _ _ => Nat.le_refl _
  · exact fun _ _ _ _ h => h
  · intro s hit low
    exact False.elim ((Nat.not_lt_of_ge low) (expensive s hit))

end W868.CoverSearch


-- Source: CountedCoverSearch.lean

namespace W868.CoverSearch

universe u v

/-- The attachment count is fixed, and only attachments costing at least
four are retained. The pool describes the proper colourings still available. -/
def CountSafe {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget m : Nat) : Prop :=
  ∀ xs : List A, xs.length = m → (∀ s ∈ xs, 4 ≤ cost s) → (xs.map cost).sum ≤ budget →
    ∃ c, pool c ∧ ∀ s ∈ xs, ¬ blocks s c

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem remove_cheap {A : Type v} {C : Type u} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} (xs : List A)
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s) :
    ∃ ys : List A, (ys.map cost).sum ≤ (xs.map cost).sum ∧ (∀ s ∈ ys, 4 ≤ cost s) ∧
      ∀ c, pool c → (∀ s ∈ ys, ¬blocks s c) → ∀ s ∈ xs, ¬blocks s c := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h),fun _ _ h => h⟩
  | cons s xs ih =>
    obtain ⟨ys,fits,floor,restore⟩ := ih
    by_cases large : 4 ≤ cost s
    · refine ⟨s :: ys,?_,?_,?_⟩
      · exact Nat.add_le_add_left fits (cost s)
      · intro a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact large
        · exact floor a tail
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact clear _ List.mem_cons_self
        · exact restore c hc (fun t ht => clear t (List.mem_cons_of_mem _ ht)) a tail
    · refine ⟨ys,?_,floor,?_⟩
      · simp only [List.map_cons,List.sum_cons]
        omega
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact fun hit => large (price _ c hc hit)
        · exact restore c hc clear a tail

theorem safe_of_counts {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget : Nat}
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s)
    (checked : ∀ m, 4*m ≤ budget → CountSafe cost blocks pool budget m) :
    SafePool cost blocks pool budget := by
  intro xs fits
  obtain ⟨ys,cheaper,floor,restore⟩ := remove_cheap xs price
  have small := Nat.le_trans cheaper fits
  obtain ⟨c,inPool,clear⟩ := checked ys.length (Nat.le_trans (floor_sum ys floor) small) ys rfl floor small
  exact ⟨c,inPool,restore c inPool clear⟩

theorem counted_pivot {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget m : Nat}
    (c : C) (inPool : pool c)
    (checked : ∀ s, blocks s c → 4 ≤ cost s → cost s + 4*m ≤ budget →
      CountSafe cost blocks (fun d => pool d ∧ ¬blocks s d) (budget-cost s) m) :
    CountSafe cost blocks pool budget (m+1) := by
  intro xs size floor fits
  by_cases clear : ∀ s ∈ xs, ¬ blocks s c
  · exact ⟨c,inPool,clear⟩
  · obtain ⟨s,fails⟩ := Classical.not_forall.mp clear
    have member : s ∈ xs := Classical.byContradiction (fun no => fails (fun h => False.elim (no h)))
    have blocked : blocks s c := Classical.byContradiction (fun no => fails (fun _ => no))
    have large := floor s member
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
    have kept : ∀ a ∈ pre ++ post, 4 ≤ cost a := by
      intro a alive
      rcases List.mem_append.mp alive with front | back
      · exact floor _ (List.mem_append_left _ front)
      · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ back))
    have length : (pre ++ post).length = m := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    have rest := floor_sum (pre ++ post) kept
    rw [length] at rest
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits rest
    have available : cost s + 4*m ≤ budget := by omega
    have smaller : ((pre ++ post).map cost).sum ≤ budget - cost s := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool',miss⟩,other⟩ := checked s blocked large available (pre++post) length kept smaller
    refine ⟨d,inPool',?_⟩
    intro a ha
    rcases List.mem_append.mp ha with front | tail
    · exact other _ (List.mem_append_left _ front)
    · rcases List.mem_cons.mp tail with rfl | back
      · exact miss
      · exact other _ (List.mem_append_right _ back)

end W868.CoverSearch


-- Source: WeightedCoverCore.lean

namespace W868.PositiveCover

universe u v

def mass {C : Type u} : List (C × Nat) → Nat
  | [] => 0
  | (_,w) :: rest => w + mass rest

def charge {C : Type u} {A : Type v} (blocks : A → C → Bool) (s : A) :
    List (C × Nat) → Nat
  | [] => 0
  | (c,w) :: rest => (if blocks s c then w else 0) + charge blocks s rest

def load {C : Type u} {A : Type v} (blocks : A → C → Bool) : List A → List (C × Nat) → Nat
  | [], _ => 0
  | s :: xs, colors => charge blocks s colors + load blocks xs colors

private theorem separate {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (c : C) (w : Nat) (colors : List (C × Nat)) :
    load blocks xs ((c,w)::colors) = load blocks xs [(c,w)] + load blocks xs colors := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [load,charge,ih]
    omega

private theorem hit_once {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {xs : List A} {c : C} (w : Nat) {s : A} (inside : s ∈ xs) (hits : blocks s c = true) :
    w ≤ load blocks xs [(c,w)] := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons a xs ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · simp only [load,charge,hits,ite_true,Nat.add_zero]
      omega
    · have smaller := ih tail
      simp only [load]
      omega

private theorem hit_every {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (colors : List (C × Nat))
    (hit : ∀ p ∈ colors, ∃ s ∈ xs, blocks s p.1 = true) :
    mass colors ≤ load blocks xs colors := by
  induction colors with
  | nil => exact Nat.zero_le _
  | cons p colors ih =>
    obtain ⟨s,mem,yes⟩ := hit p List.mem_cons_self
    have left := hit_once p.2 mem yes
    have right := ih (fun q hq => hit q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨c,w⟩
    change w ≤ load blocks xs [(c,w)] at left
    rw [separate]
    change w + mass colors ≤ _
    omega

private theorem price_sum {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (cost : A → Nat) (xs : List A) (colors : List (C × Nat)) (scale offset : Int)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset) :
    (load blocks xs colors : Int) ≤ scale * ((xs.map cost).sum : Int) + offset * (xs.length : Int) := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    have head := price a List.mem_cons_self
    have tail := ih (fun s hs => price s (List.mem_cons_of_mem _ hs))
    simp only [load,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ,
      Int.mul_add,Int.mul_one]
    omega

/-- The certificate gives nonnegative integer weights as natural numbers.
A signed offset charges each attachment, and the total charge is bounded
using the exact attachment count. -/
theorem weighted_list {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {cost : A → Nat} {pool : C → Prop} (xs : List A) (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (budget : Nat)
    (scaleNonneg : 0 ≤ scale) (fits : (xs.map cost).sum ≤ budget)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int)) :
    ∃ c, pool c ∧ ∀ s ∈ xs, blocks s c = false := by
  apply Classical.byContradiction
  intro missing
  have hit (p : C × Nat) (inside : p ∈ colors) : ∃ s ∈ xs, blocks s p.1 = true := by
    apply Classical.byContradiction
    intro nobody
    apply missing
    refine ⟨p.1,valid p inside,?_⟩
    intro s mem
    cases yes : blocks s p.1 with
    | false => rfl
    | true => exact False.elim (nobody ⟨s,mem,yes⟩)
  have lower := hit_every blocks xs colors hit
  have upper := price_sum blocks cost xs colors scale offset price
  have castFits : ((xs.map cost).sum : Int) ≤ (budget : Int) := by omega
  have monotone := Int.mul_le_mul_of_nonneg_left castFits scaleNonneg
  omega

end W868.PositiveCover


-- Source: CountedCoverLeaves.lean

namespace W868.PositiveCover

open W868.CoverSearch

universe u v

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem member_budget {A : Type v} {cost : A → Nat} {m budget : Nat}
    (xs : List A) (size : xs.length = m) (floor : ∀ a ∈ xs, 4 ≤ cost a)
    (fits : (xs.map cost).sum ≤ budget) {s : A} (inside : s ∈ xs) :
    cost s + 4*(m-1) ≤ budget := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
  have rest := floor_sum (cost:=cost) (pre++post) (by
    intro a h
    rcases List.mem_append.mp h with earlier | later
    · exact floor _ (List.mem_append_left _ earlier)
    · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at rest size fits
  omega

theorem constant_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (c : C) (valid : pool c)
    (clear : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget → blocks s c = false) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  refine ⟨c,valid,?_⟩
  intro s inside hit
  have empty := clear s (floor s inside) (member_budget xs size floor fits inside)
  exact Bool.false_ne_true (empty.symm.trans hit)

/-- A weight leaf with a signed per-attachment offset. All terms checked by
a concrete certificate are integer expressions and Boolean lookups. -/
theorem weighted_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (scaleNonneg : 0 ≤ scale)
    (prices : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget →
      (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass colors : Int)) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  have exactExcess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int) := by
    rw [size]
    exact excess
  obtain ⟨c,belongs,clear⟩ := weighted_list xs colors valid scale offset budget scaleNonneg fits
    (fun s inside => prices s (floor s inside) (member_budget xs size floor fits inside)) exactExcess
  exact ⟨c,belongs,fun s inside h => Bool.false_ne_true ((clear s inside).symm.trans h)⟩

end W868.PositiveCover


-- Source: SevenFamilyCert.lean


namespace W868.SevenFamily

abbrev V := Fin 7
abbrev Colour := Fin 4
abbrev Subset := Fin 128

def contains (s : Subset) (v : V) : Prop := s.val.testBit v.val = true

def pairIndex (i j : Nat) : Nat :=
  let b := max i j
  b * (b - 1) / 2 + min i j

def adjacent (E : Nat) (i j : V) : Bool := i != j && E.testBit (pairIndex i j)

def paint (codes : Array Nat) (k v : V) : Colour :=
  ⟨(codes[k.val]?.getD 0 >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def slot (w o : Nat) : V :=
  ⟨((w >>> o) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def missing (w : Nat) (i : V) : Colour :=
  ⟨(w >>> (7 + 2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

def Proper (E : Nat) (codes : Array Nat) : Prop :=
  ∀ k i j : V, adjacent E i j = true → paint codes k i ≠ paint codes k j

def RowOK (E : Nat) (codes : Array Nat) (s : Subset) (w : Nat) : Prop :=
  if w.testBit 0 then
    contains s (slot w 1) ∧ contains s (slot w 4) ∧ contains s (slot w 7) ∧
    adjacent E (slot w 1) (slot w 4) = true ∧ adjacent E (slot w 1) (slot w 7) = true ∧
    adjacent E (slot w 4) (slot w 7) = true
  else
    ∀ k : V, k ≠ slot w 1 → k ≠ slot w 4 →
      ∀ v : V, contains s v → paint codes k v ≠ missing w k

instance (s : Subset) (v : V) : Decidable (contains s v) := by
  unfold contains
  infer_instance

instance (E : Nat) (c : Array Nat) : Decidable (Proper E c) := by
  unfold Proper
  infer_instance

instance (E : Nat) (c : Array Nat) (s : Subset) (w : Nat) : Decidable (RowOK E c s w) := by
  unfold RowOK
  split <;> infer_instance

def TriangleFreeOn (R : V → V → Prop) (s : Subset) : Prop :=
  ∀ i j k : V, contains s i → contains s j → contains s k → R i j → R i k → R j k → False

def HasFamily (R : V → V → Prop) : Prop :=
  ∃ f : V → V → Colour, (∀ k i j : V, R i j → f k i ≠ f k j) ∧
    ∀ s : Subset, TriangleFreeOn R s → ∃ a b : V, ∀ k : V, k ≠ a → k ≠ b →
      ∃ t : Colour, ∀ v : V, contains s v → f k v ≠ t

theorem checked_family (E : Nat) (codes rows : Array Nat) (proper : Proper E codes)
    (checked : ∀ s : Subset, RowOK E codes s (rows[s.val]?.getD 0)) :
    HasFamily (fun i j => adjacent E i j = true) := by
  refine ⟨paint codes,proper,?_⟩
  intro s free
  let w := rows[s.val]?.getD 0
  have row : RowOK E codes s w := checked s
  unfold RowOK at row
  split at row
  · obtain ⟨x,y,z,xy,xz,yz⟩ := row
    exact False.elim (free _ _ _ x y z xy xz yz)
  · exact ⟨slot w 1,slot w 4,fun k h k' => ⟨missing w k,row k h k'⟩⟩

end W868.SevenFamily


-- Source: SevenCatalogueStep.lean

namespace W868.SevenFamily

abbrev Relation (n : Nat) := Fin n → Fin n → Bool

def bits {n : Nat} (E : Nat) (x y : Fin n) : Bool :=
  x != y && E.testBit (pairIndex x.val y.val)

def extension (n E m : Nat) (x y : Fin (n+1)) : Bool :=
  if x.val = n then
    if y.val = n then false else m.testBit y.val
  else
    if y.val = n then m.testBit x.val else bits E x y

def Represents {n : Nat} (A B : Relation n) : Prop :=
  ∃ p : Fin n → Fin n, (∀ x, ∃ y, p y = x) ∧ ∀ i j, B (p i) (p j) = A i j

theorem rep_trans {n : Nat} {A B C : Relation n} (ab : Represents A B) (bc : Represents B C) :
    Represents A C := by
  obtain ⟨p,ps,ph⟩ := ab
  obtain ⟨q,qs,qh⟩ := bc
  refine ⟨q ∘ p, ?_, fun i j => (qh (p i) (p j)).trans (ph i j)⟩
  intro x
  obtain ⟨y,rfl⟩ := qs x
  obtain ⟨z,rfl⟩ := ps y
  exact ⟨z,rfl⟩

theorem pack_bits {n : Nat} (f : Fin n → Bool) :
    ∃ m : Fin (2^n), ∀ i : Fin n, m.val.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,correct⟩ := ih (fun i => f i.succ)
    let b : Nat := if f 0 then 1 else 0
    have small : b < 2^1 := by cases h : f 0 <;> simp [b,h]
    have val : b.testBit 0 = f 0 := by cases h : f 0 <;> simp [b,h]
    have size : 2^1 * m.val + b < 2^(n+1) := by
      have hm := m.isLt
      rw [Nat.pow_succ]
      omega
    refine ⟨⟨2^1 * m.val + b,size⟩,?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change (2^1*m.val+b).testBit 0 = f 0
      rw [Nat.testBit_two_pow_mul_add _ small]
      exact val
    | succ i =>
      change (2^1*m.val+b).testBit (i.val+1) = f i.succ
      rw [Nat.testBit_two_pow_mul_add _ small]
      simpa using correct i

def Covers (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ∃ k : Fin count, Represents (bits (table k)) R

theorem initial : Covers 0 1 (fun _ => 0) := by
  intro R _ _
  exact ⟨0,id,fun x => ⟨x,rfl⟩,fun i => Fin.elim0 i⟩

theorem advance {n c d : Nat} {old : Fin c → Nat} {next : Fin d → Nat}
    (prev : Covers n c old)
    (steps : ∀ k (m : Fin (2^n)), ∃ h : Fin d,
      Represents (bits (next h)) (extension n (old k) m.val)) :
    Covers (n+1) d next := by
  intro R diag sym
  obtain ⟨k,p,onto,ph⟩ := prev (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc)
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  obtain ⟨h,ref⟩ := steps k m
  refine ⟨h,rep_trans ref ?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j => simpa [q,extension,Nat.ne_of_lt j.isLt] using (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (3*i.val)) % 8) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def StepOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (StepOK n old m new p inv) := by
  unfold StepOK
  infer_instance

theorem checked_step {n old m new p inv : Nat} (ok : StepOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.SevenFamily


-- Source: NineMaskSemantics.lean

namespace W868.NineMasks

open W868.CoverSearch W868.PositiveCover

abbrev Vertex := Fin 9
abbrev Mask := Fin 512

def support (s : Mask) : List Vertex := (List.finRange 9).filter (fun v => s.val.testBit v.val)
def cost (s : Mask) : Nat := (support s).length
def paint (c : Nat) (v : Vertex) : Fin 4 := ⟨(c >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def blocks (s : Mask) (c : Nat) : Bool :=
  decide (∀ k : Fin 4, (support s).any (fun v => decide (paint c v = k)) = true)

theorem blocks_iff (s : Mask) (c : Nat) :
    blocks s c = true ↔ ∀ k : Fin 4, ∃ v ∈ support s, paint c v = k := by
  simp only [blocks,decide_eq_true_eq,List.any_eq_true]

def Proper (E c : Nat) : Prop :=
  ∀ i j : Vertex, W868.SevenFamily.bits E i j = true → paint c i ≠ paint c j

instance (E c : Nat) : Decidable (Proper E c) := by unfold Proper; infer_instance

def Legal (E : Nat) (s : Mask) : Prop :=
  ∀ a ∈ support s, ∀ b ∈ support s, ∀ c ∈ support s,
    W868.SevenFamily.bits E a b = true → W868.SevenFamily.bits E a c = true →
      W868.SevenFamily.bits E b c = true → False

def edgeCount (E : Nat) : Nat := ((List.finRange 36).filter (fun i => E.testBit i.val)).length

def Result (E budget : Nat) : Prop :=
  ∀ xs : List Mask, (∀ s ∈ xs, Legal E s) → (xs.map cost).sum ≤ budget →
    ∃ c : Nat, Proper E c ∧ ∀ s ∈ xs, blocks s c = false

private theorem spare_three : ∀ a b c : Fin 4, ∃ k : Fin 4, a ≠ k ∧ b ≠ k ∧ c ≠ k := by decide

private theorem short_list (xs : List Vertex) (small : xs.length < 4) (f : Vertex → Fin 4) :
    ∃ k : Fin 4, ∀ v ∈ xs, f v ≠ k := by
  cases xs with
  | nil => exact ⟨0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a xs =>
    cases xs with
    | nil =>
      obtain ⟨k,h,_,_⟩ := spare_three (f a) (f a) (f a)
      refine ⟨k,?_⟩
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      subst v
      exact h
    | cons b xs =>
      cases xs with
      | nil =>
        obtain ⟨k,ha,hb,_⟩ := spare_three (f a) (f b) (f b)
        refine ⟨k,?_⟩
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · exact ha
        · exact hb
      | cons c xs =>
        cases xs with
        | nil =>
          obtain ⟨k,ha,hb,hc⟩ := spare_three (f a) (f b) (f c)
          refine ⟨k,?_⟩
          intro v hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
        | cons d rest =>
          simp only [List.length_cons] at small
          omega

theorem blocking_cost (s : Mask) (c : Nat) (hit : blocks s c = true) : 4 ≤ cost s := by
  apply Classical.byContradiction
  intro small
  obtain ⟨k,avoids⟩ := short_list (support s) (by unfold cost at small; omega) (paint c)
  obtain ⟨v,inside,eq⟩ := (blocks_iff s c).mp hit k
  exact avoids v inside eq

abbrev Triple := Vertex × Vertex × Vertex

def triMask (t : Triple) : Nat := (2^t.1.val ||| 2^t.2.1.val) ||| 2^t.2.2.val

def Triangle (E : Nat) (t : Triple) : Prop :=
  W868.SevenFamily.bits E t.1 t.2.1 = true ∧
  W868.SevenFamily.bits E t.1 t.2.2 = true ∧
  W868.SevenFamily.bits E t.2.1 t.2.2 = true

instance (E : Nat) (t : Triple) : Decidable (Triangle E t) := by unfold Triangle; infer_instance

def fastLegal (triangles : List Triple) (s : Mask) : Bool :=
  triangles.all (fun t => decide (s.val &&& triMask t ≠ triMask t))

abbrev Attachment (triangles : List Triple) := {s : Mask // fastLegal triangles s = true}

theorem support_member (s : Mask) (v : Vertex) : v ∈ support s ↔ s.val.testBit v.val = true := by
  simp [support]

private theorem tri_inside (s : Mask) (t : Triple) (inside : s.val &&& triMask t = triMask t) :
    t.1 ∈ support s ∧ t.2.1 ∈ support s ∧ t.2.2 ∈ support s := by
  have bit (v : Vertex) (yes : (triMask t).testBit v.val = true) : v ∈ support s := by
    apply (support_member s v).mpr
    have h := congrArg (fun n : Nat => n.testBit v.val) inside
    simpa [Nat.testBit_and,yes] using h
  refine ⟨bit _ ?_,bit _ ?_,bit _ ?_⟩ <;>
    simp [triMask,Nat.testBit_or,Nat.testBit_two_pow]

theorem legal_fast {E : Nat} {triangles : List Triple} (valid : ∀ t ∈ triangles, Triangle E t)
    (s : Mask) (legal : Legal E s) : fastLegal triangles s = true := by
  apply List.all_eq_true.mpr
  intro t ht
  apply decide_eq_true
  intro subset
  obtain ⟨a,b,c⟩ := tri_inside s t subset
  obtain ⟨ab,ac,bc⟩ := valid t ht
  exact legal _ a _ b _ c ab ac bc

def Pool (E : Nat) (previous : List Mask) (c : Nat) : Prop :=
  Proper E c ∧ ∀ s ∈ previous, blocks s c = false

def Task (E : Nat) (triangles : List Triple) (previous : List Mask) (budget m : Nat) : Prop :=
  CountSafe (fun s : Attachment triangles => cost s.val)
    (fun s c => blocks s.val c = true) (Pool E previous) budget m

theorem zero_count {E : Nat} {triangles : List Triple} {previous : List Mask} {budget : Nat}
    (c : Nat) (valid : Pool E previous c) : Task E triangles previous budget 0 := by
  intro xs size _ _
  have eq : xs = [] := List.length_eq_zero_iff.mp size
  subst xs
  exact ⟨c,valid,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem finish {E budget : Nat} (triangles : List Triple)
    (valid : ∀ t ∈ triangles, Triangle E t)
    (cases : ∀ m, 4*m ≤ budget → Task E triangles [] budget m) : Result E budget := by
  have all := safe_of_counts
    (cost := fun s : Attachment triangles => cost s.val)
    (blocks := fun s c => blocks s.val c = true) (pool := Pool E [])
    (fun s c _ hit => blocking_cost s.val c hit) cases
  intro xs allowed fits
  have lift (ys : List Mask) (okay : ∀ s ∈ ys, Legal E s) :
      ∃ zs : List (Attachment triangles), zs.map (fun a => a.val) = ys := by
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons s ys ih =>
      obtain ⟨zs,eq⟩ := ih (fun a ha => okay a (List.mem_cons_of_mem _ ha))
      exact ⟨⟨s,legal_fast valid s (okay s List.mem_cons_self)⟩ :: zs,congrArg (List.cons s) eq⟩
  obtain ⟨zs,eq⟩ := lift xs allowed
  have charge : (zs.map (fun a => cost a.val)).sum = (xs.map cost).sum := by
    rw [←eq,List.map_map]
    rfl
  obtain ⟨c,hc,avoid⟩ := all zs (by rw [charge]; exact fits)
  refine ⟨c,hc.1,?_⟩
  intro s hs
  rw [←eq] at hs
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hs
  cases h : blocks a.val c with
  | false => rfl
  | true => exact False.elim (avoid a mem h)

end W868.NineMasks


-- Source: NineCatalogue.lean

namespace W868.NineCatalogue

open W868.SevenFamily

def HasFour {n : Nat} (R : Relation n) : Prop :=
  ∃ a b c d, R a b = true ∧ R a c = true ∧ R a d = true ∧
    R b c = true ∧ R b d = true ∧ R c d = true

def ThreeColourable {n : Nat} (R : Relation n) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ i j, R i j = true → f i ≠ f j

def CoversFree (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ¬ HasFour R → ∃ k : Fin count, Represents (bits (table k)) R

def CoversOrThree (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ¬ HasFour R → ThreeColourable R ∨ ∃ k : Fin count, Represents (bits (table k)) R

theorem four_transport {n : Nat} {A B : Relation n}
    (ref : Represents A B) (h : HasFour A) : HasFour B := by
  obtain ⟨p,_,adj⟩ := ref
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := h
  exact ⟨p a,p b,p c,p d,(adj _ _).trans ab,(adj _ _).trans ac,
    (adj _ _).trans ad,(adj _ _).trans bc,(adj _ _).trans bd,(adj _ _).trans cd⟩

theorem three_transport {n : Nat} {A B : Relation n}
    (ref : Represents A B) (h : ThreeColourable A) : ThreeColourable B := by
  obtain ⟨p,onto,adj⟩ := ref
  obtain ⟨f,proper⟩ := h
  let g (x : Fin n) := Classical.choose (onto x)
  have right (x : Fin n) : p (g x) = x := Classical.choose_spec (onto x)
  refine ⟨fun x => f (g x),?_⟩
  intro x y edge
  apply proper
  rw [←adj,right,right]
  exact edge

theorem filter_coverage {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : Covers n a old)
    (filter : ∀ k, HasFour (bits (n := n) (old k)) ∨ ∃ j, next j = old k) :
    CoversFree n b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover R diag sym
  rcases filter k with four | ⟨j,same⟩
  · exact False.elim (free (four_transport ref four))
  · exact ⟨j,by simpa only [same] using ref⟩

theorem extension_rep {n : Nat} (R : Relation (n+1)) (E : Nat)
    (diag : ∀ i, R i i = false) (sym : ∀ i j, R i j = R j i)
    (ref : Represents (bits E) (fun i j : Fin n => R i.castSucc j.castSucc)) :
    ∃ m : Fin (2^n), Represents (extension n E m.val) R := by
  obtain ⟨p,onto,ph⟩ := ref
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  refine ⟨m,?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j =>
        simpa [q,extension,Nat.ne_of_lt j.isLt] using
          (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr
            (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

theorem restrict_free {n : Nat} {R : Relation (n+1)} (free : ¬ HasFour R) :
    ¬ HasFour (fun i j : Fin n => R i.castSucc j.castSucc) := by
  intro ⟨a,b,c,d,edges⟩
  exact free ⟨a.castSucc,b.castSucc,c.castSucc,d.castSucc,edges⟩

theorem advance_free {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : CoversFree n a old)
    (step : ∀ k (m : Fin (2^n)), HasFour (extension n (old k) m.val) ∨
      ∃ j, Represents (bits (next j)) (extension n (old k) m.val)) :
    CoversFree (n+1) b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc) (restrict_free free)
  obtain ⟨m,extended⟩ := extension_rep R (old k) diag sym ref
  rcases step k m with four | ⟨j,chosen⟩
  · exact False.elim (free (four_transport extended four))
  · exact ⟨j,rep_trans chosen extended⟩

theorem advance_terminal {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : CoversFree n a old)
    (step : ∀ k (m : Fin (2^n)), HasFour (extension n (old k) m.val) ∨
      ThreeColourable (extension n (old k) m.val) ∨
      ∃ j, Represents (bits (next j)) (extension n (old k) m.val)) :
    CoversOrThree (n+1) b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc) (restrict_free free)
  obtain ⟨m,extended⟩ := extension_rep R (old k) diag sym ref
  rcases step k m with four | three | ⟨j,chosen⟩
  · exact False.elim (free (four_transport extended four))
  · exact Or.inl (three_transport extended three)
  · exact Or.inr ⟨j,rep_trans chosen extended⟩

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (4*i.val)) % 16) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def PermutationOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (PermutationOK n old m new p inv) := by
  unfold PermutationOK
  infer_instance

theorem checked_permutation {n old m new p inv : Nat}
    (ok : PermutationOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.NineCatalogue


-- Source: NineMaskGraph.lean

namespace W868.NineMasks

open SimpleGraph W868.SevenFamily W868.NineCover

/-- Every bit counted by the numerical certificate is a distinct graph
edge, even if the graph is presented through an arbitrary permutation. -/
theorem edge_count_le (E : Nat) (K : SimpleGraph Vertex) (p : Vertex ≃ Vertex)
    (rel : ∀ i j, K.Adj (p i) (p j) ↔ bits E i j = true) :
    edgeCount E ≤ Nat.card K.edgeSet := by
  classical
  have endpoints : ∀ k : Fin 36, ∃ q : Vertex × Vertex,
      q.1 ≠ q.2 ∧ pairIndex q.1.val q.2.val = k.val := by decide
  choose q hq using endpoints
  let A := {k : Fin 36 // E.testBit k.val = true}
  let send (k : A) : K.edgeSet := ⟨s(p (q k.val).1,p (q k.val).2), by
    apply K.mem_edgeSet.mpr
    apply (rel _ _).mpr
    simp [bits,(hq k.val).1,(hq k.val).2,k.property]⟩
  have injective : Function.Injective send := by
    intro k l equal
    have unordered := congrArg (fun e : K.edgeSet => e.val) equal
    change s(p (q k.val).1,p (q k.val).2) = s(p (q l.val).1,p (q l.val).2) at unordered
    apply Subtype.ext
    apply Fin.ext
    rcases Sym2.eq_iff.mp unordered with ⟨a,b⟩ | ⟨a,b⟩
    · have qa := p.injective a
      have qb := p.injective b
      calc
        k.val.val = pairIndex (q k.val).1.val (q k.val).2.val := (hq k.val).2.symm
        _ = pairIndex (q l.val).1.val (q l.val).2.val := by rw [qa,qb]
        _ = l.val.val := (hq l.val).2
    · have qa := p.injective a
      have qb := p.injective b
      calc
        k.val.val = pairIndex (q k.val).1.val (q k.val).2.val := (hq k.val).2.symm
        _ = pairIndex (q l.val).2.val (q l.val).1.val := by rw [qa,qb]
        _ = pairIndex (q l.val).1.val (q l.val).2.val := by
          simp only [pairIndex,Nat.max_comm,Nat.min_comm]
        _ = l.val.val := (hq l.val).2
  have count : Fintype.card A = edgeCount E := by
    rw [Fintype.card_subtype]
    have distinct : ((List.finRange 36).filter (fun k => E.testBit k.val)).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange _)
    simpa only [edgeCount,List.toFinset_filter,List.toFinset_finRange] using
      List.toFinset_card_of_nodup distinct
  have bound := Fintype.card_le_of_injective send injective
  rw [count,←Nat.card_eq_fintype_card] at bound
  exact bound

/-- Encode a finite neighbourhood after pulling it back along a graph
permutation. The number of set bits is exactly its original cardinality. -/
theorem neighborhood_mask (p : Vertex ≃ Vertex) (N : Finset Vertex) :
    ∃ s : Mask, cost s = N.card ∧ ∀ i, i ∈ support s ↔ p i ∈ N := by
  classical
  obtain ⟨s,code⟩ := pack_bits (fun i : Vertex => decide (p i ∈ N))
  change Fin 512 at s
  have inside (i : Vertex) : i ∈ support s ↔ p i ∈ N := by
    rw [support_member,code]
    simp only [decide_eq_true_eq]
  have image : (support s).toFinset.map p.toEmbedding = N := by
    ext x
    simp only [Finset.mem_map,List.mem_toFinset]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (inside i).mp hi
    · intro hx
      refine ⟨p.symm x,(inside _).mpr ?_,p.apply_symm_apply x⟩
      simpa only [Equiv.apply_symm_apply] using hx
  have nodup : (support s).Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  refine ⟨s,?_,inside⟩
  calc
    cost s = (support s).toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _ = ((support s).toFinset.map p.toEmbedding).card := (Finset.card_map _).symm
    _ = N.card := congrArg Finset.card image

/-- A single checked numerical core supplies the exact positive-neighbourhood
conclusion used by the graph reduction. -/
theorem graph_of_result {E : Nat} (K : SimpleGraph Vertex) (p : Vertex ≃ Vertex)
    (rel : ∀ i j, K.Adj (p i) (p j) ↔ bits E i j = true)
    (verified : Result E (28-edgeCount E)) (L : List (Finset Vertex))
    (allowed : ∀ N ∈ L, Admissible K N)
    (budget : Nat.card K.edgeSet + (L.map Finset.card).sum ≤ 28) :
    ∃ f : Vertex → Fin 4, (∀ i j, K.Adj i j → f i ≠ f j) ∧
      ∀ N ∈ L, ∃ c : Fin 4, ∀ i ∈ N, f i ≠ c := by
  classical
  choose encode counted membership using neighborhood_mask p
  let xs := L.map encode
  have legal : ∀ s ∈ xs, Legal E s := by
    intro s hs
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hs
    intro a ha b hb c hc ab ac bc
    exact allowed N hN (p a) ((membership N a).mp ha) (p b) ((membership N b).mp hb)
      (p c) ((membership N c).mp hc) ((rel a b).mpr ab) ((rel a c).mpr ac) ((rel b c).mpr bc)
  have sumCost : (xs.map cost).sum = (L.map Finset.card).sum := by
    simp only [xs,List.map_map,Function.comp_def,counted]
  have fits : (xs.map cost).sum ≤ 28-edgeCount E := by
    rw [sumCost]
    have smaller := edge_count_le E K p rel
    omega
  obtain ⟨c,proper,clear⟩ := verified xs legal fits
  refine ⟨fun i => paint c (p.symm i),?_,?_⟩
  · intro i j edge
    apply proper
    apply (rel _ _).mp
    simpa only [Equiv.apply_symm_apply] using edge
  · intro N hN
    have absent : blocks (encode N) c = false := clear _ (List.mem_map.mpr ⟨N,hN,rfl⟩)
    have not_all : ¬ ∀ k : Fin 4, ∃ v ∈ support (encode N), paint c v = k := by
      intro all
      exact Bool.false_ne_true (absent.symm.trans ((blocks_iff _ _).mpr all))
    obtain ⟨k,hk⟩ := Classical.not_forall.mp not_all
    refine ⟨k,?_⟩
    intro i hi eq
    apply hk
    refine ⟨p.symm i,(membership N _).mpr ?_,eq⟩
    simpa only [Equiv.apply_symm_apply] using hi

private theorem no_four (K : SimpleGraph Vertex) [DecidableRel K.Adj] (free : K.CliqueFree 4) :
    ¬ W868.NineCatalogue.HasFour (fun i j => decide (K.Adj i j)) := by
  rintro ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩
  have hab := of_decide_eq_true ab
  have hac := of_decide_eq_true ac
  have had := of_decide_eq_true ad
  have hbc := of_decide_eq_true bc
  have hbd := of_decide_eq_true bd
  have hcd := of_decide_eq_true cd
  let f : Fin 4 → Vertex := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i ≠ j) : K.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f,SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g K := ⟨f,fun h => linked _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

/-- The only premises in the final finite reduction are kernel-checked
catalogue completeness and one positive numerical certificate per core. -/
theorem positive_nine_of_catalogue {count : Nat} (table : Fin count → Nat)
    (coverage : W868.NineCatalogue.CoversOrThree 9 count table)
    (verified : ∀ k, Result (table k) (28-edgeCount (table k))) : PositiveNine := by
  classical
  intro K L free allowed budget
  let R : Relation 9 := fun i j => decide (K.Adj i j)
  have diag (i : Vertex) : R i i = false := by simp [R]
  have sym (i j : Vertex) : R i j = R j i := by simp only [R,K.adj_comm]
  rcases coverage R diag sym (no_four K free) with ⟨f,proper⟩ | ⟨k,p,onto,rel⟩
  · refine ⟨fun i => (f i).castLE (by decide),?_,fun N _ => ⟨3,?_⟩⟩
    · intro i j edge same
      apply proper i j (by simpa only [R,decide_eq_true_eq] using edge)
      exact Fin.ext (congrArg (fun x : Fin 4 => x.val) same)
    · intro i _ same
      have eq := congrArg Fin.val same
      have small := (f i).isLt
      change (f i).val = 3 at eq
      omega
  · let e : Vertex ≃ Vertex := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
    apply graph_of_result K e (E := table k) ?_ (verified k) L allowed budget
    intro i j
    have same : decide (K.Adj (e i) (e j)) = bits (table k) i j := rel i j
    rw [←same]
    simp only [decide_eq_true_eq]

end W868.NineMasks


#print axioms W868.NineMasks.edge_count_le
#print axioms W868.NineMasks.neighborhood_mask
#print axioms W868.NineMasks.graph_of_result
#print axioms W868.NineMasks.positive_nine_of_catalogue

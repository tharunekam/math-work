import Mathlib
set_option autoImplicit false
set_option warningAsError true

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

#print axioms W868.CriticalRemainder.exists_critical_remainder_succ
#print axioms W868.CriticalRemainder.exists_critical_remainder

namespace W868.NineEdgeColour

open SimpleGraph
open scoped BigOperators

/-- No clique hypothesis is needed: ten edges are required even to obstruct
an ordinary proper four-colouring of a finite simple graph. -/
theorem four_colour_of_nine_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edges : Nat.card G.edgeSet ≤ 9) : G.Colorable 4 := by
  classical
  by_contra bad
  obtain ⟨s, hard, deletions⟩ := W868.CriticalRemainder.exists_critical_remainder G bad
  let H := G.induce (s : Set V)
  let copy : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have cap : Nat.card H.edgeSet ≤ 9 :=
    (Nat.card_le_card_of_injective _ copy.mapEdgeSet.injective).trans edges
  have edgeCap : H.edgeFinset.card ≤ 9 := by
    simpa only [Nat.card_eq_fintype_card, H.card_edgeSet] using cap
  have minDeg (v : (s : Set V)) : 4 ≤ H.degree v := by
    obtain ⟨_, _, _, d⟩ := deletions v
    change 4 ≤ Nat.card (H.neighborSet v) at d
    rw [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree] at d
    exact d
  have sum : (∑ _ : (s : Set V), (4 : ℕ)) ≤ ∑ v : (s : Set V), H.degree v :=
    Finset.sum_le_sum (fun v _ => minDeg v)
  rw [H.sum_degrees_eq_twice_card_edges] at sum
  have bound : Fintype.card ↥(s : Set V) * 4 ≤ 2 * H.edgeFinset.card := by simpa using sum
  have short : Fintype.card ↥(s : Set V) ≤ 4 := by omega
  let idx : ↥(s : Set V) ↪ Fin 4 := (Fintype.equivFin ↥(s : Set V)).toEmbedding.trans (Fin.castLEEmb short)
  exact hard ⟨SimpleGraph.Coloring.mk idx (fun {x y} xy h => xy.ne (idx.injective h))⟩

/-- Three colours for unordered edges between four vertex colours, by
nonzero difference in the Klein four-group. Diagonal entries are unused. -/
def difference : Fin 4 → Fin 4 → Fin 3 :=
  let r : Vector (Vector (Fin 3) 4) 4 := ⟨#[
    ⟨#[0,0,1,2],rfl⟩, ⟨#[0,0,2,1],rfl⟩,
    ⟨#[1,2,0,0],rfl⟩, ⟨#[2,1,0,0],rfl⟩],rfl⟩
  fun x y => (r.get x).get y

theorem difference_symm : ∀ x y, difference x y = difference y x := by decide

theorem difference_triangle : ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
    difference x y ≠ difference y z ∧ difference y z ≠ difference z x ∧
      difference z x ≠ difference x y := by decide

/-- Every actual triangle, hence every prescribed subfamily, maps to the
three distinct edges of one K₃. The map is symmetric on its endpoints. -/
theorem folds_all_triangles {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edges : Nat.card G.edgeSet ≤ 9) :
    ∃ edge : V → V → Fin 3, (∀ x y, edge x y = edge y x) ∧
      ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
        edge x y ≠ edge y z ∧ edge y z ≠ edge z x ∧ edge z x ≠ edge x y := by
  obtain ⟨c⟩ := four_colour_of_nine_edges G edges
  exact ⟨fun x y => difference (c x) (c y), fun _ _ => difference_symm _ _,
    fun _ _ _ xy yz zx => difference_triangle _ _ _ (c.valid xy) (c.valid yz) (c.valid zx)⟩

end W868.NineEdgeColour

#print axioms W868.NineEdgeColour.four_colour_of_nine_edges
#print axioms W868.NineEdgeColour.difference_symm
#print axioms W868.NineEdgeColour.difference_triangle
#print axioms W868.NineEdgeColour.folds_all_triangles

namespace W868.FiveFace

open scoped BigOperators

variable {X : Type*} [DecidableEq X]

/-- Count pairs (x,t) with x in both the chosen vertex support and the face. -/
theorem sum_incidence (s : Finset X) (R : Finset (Finset X)) :
    (∑ x ∈ s, (R.filter fun t => x ∈ t).card) = ∑ t ∈ R, (t ∩ s).card := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ t ∈ R, if x ∈ t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ t ∈ R, ∑ x ∈ s, if x ∈ t then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      have eq : s.filter (fun x => x ∈ t) = t ∩ s := by ext x; simp [and_comm]
      rw [← eq, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The set of possible active neighbours contributed by faces containing x. -/
def near (s : Finset X) (R : Finset (Finset X)) (x : X) : Finset X :=
  (R.filter fun t => x ∈ t).biUnion fun t => (t ∩ s).erase x

theorem near_bound (s : Finset X) (R : Finset (Finset X)) {x : X} (hx : x ∈ s) (k : ℕ)
    (arity : ∀ t ∈ R, (t ∩ s).card ≤ k+1) :
    (near s R x).card ≤ (R.filter fun t => x ∈ t).card * k := by
  classical
  calc
    _ ≤ ∑ t ∈ R.filter (fun t => x ∈ t), ((t ∩ s).erase x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ R.filter (fun t => x ∈ t), k := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hr, xt⟩ := Finset.mem_filter.mp ht
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨xt, hx⟩)]
      have := arity t hr
      omega
    _ = _ := by simp

/-- A critical shadow on at most five triangles either has at most three
active labels, or all its relevant faces together use at most nine labels. -/
theorem five_face_count (s : Finset X) (R : Finset (Finset X)) (few : R.card ≤ 5)
    (arity : ∀ t ∈ R, t.card = 3) (relevant : ∀ t ∈ R, 2 ≤ (t ∩ s).card)
    (minimum : ∀ x ∈ s, 3 ≤ (near s R x).card) :
    s.card ≤ 3 ∨ (R.biUnion id).card ≤ 9 := by
  classical
  let inside := ∑ t ∈ R, (t ∩ s).card
  let outside := ∑ t ∈ R, (t \ s).card
  have maxIn (t : Finset X) (ht : t ∈ R) : (t ∩ s).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (arity t ht)
  have total : inside + outside = R.card * 3 := by
    dsimp only [inside, outside]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ R, 3 := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (Finset.card_inter_add_card_sdiff t s).trans (arity t ht)
      _ = _ := by simp
  by_cases full : ∃ t ∈ R, (t ∩ s).card = 3
  · right
    have two (x : X) (hx : x ∈ s) : 2 ≤ (R.filter fun t => x ∈ t).card := by
      have lim := near_bound s R hx 2 maxIn
      have deg := minimum x hx
      omega
    have double : s.card * 2 ≤ inside := by
      calc
        _ = ∑ _ ∈ s, 2 := by simp
        _ ≤ ∑ x ∈ s, (R.filter fun t => x ∈ t).card := Finset.sum_le_sum two
        _ = _ := sum_incidence s R
    obtain ⟨t, ht, whole⟩ := full
    have under : outside < R.card := by
      have strict : (∑ u ∈ R, (u \ s).card) < ∑ _ ∈ R, 1 := by
        apply Finset.sum_lt_sum
        · intro u hu
          have eq := Finset.card_inter_add_card_sdiff u s
          have aa := arity u hu
          have rr := relevant u hu
          omega
        · refine ⟨t, ht, ?_⟩
          have eq := Finset.card_inter_add_card_sdiff t s
          have aa := arity t ht
          omega
      change (∑ u ∈ R, (u \ s).card) < R.card
      simpa using strict
    have subset : R.biUnion id ⊆ s ∪ R.biUnion (fun t => t \ s) := by
      intro x hx
      obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp hx
      by_cases xs : x ∈ s
      · exact Finset.mem_union_left _ xs
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_sdiff.mpr ⟨xt, xs⟩⟩)
    have bound : (R.biUnion id).card ≤ s.card + outside :=
      (Finset.card_le_card subset).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    omega
  · left
    have maxTwo (t : Finset X) (ht : t ∈ R) : (t ∩ s).card ≤ 2 := by
      have lim := maxIn t ht
      have ne : (t ∩ s).card ≠ 3 := fun h => full ⟨t, ht, h⟩
      omega
    have three (x : X) (hx : x ∈ s) : 3 ≤ (R.filter fun t => x ∈ t).card := by
      have lim := near_bound s R hx 1 maxTwo
      have deg := minimum x hx
      omega
    have triple : s.card * 3 ≤ inside := by
      calc
        _ = ∑ _ ∈ s, 3 := by simp
        _ ≤ ∑ x ∈ s, (R.filter fun t => x ∈ t).card := Finset.sum_le_sum three
        _ = _ := sum_incidence s R
    have cap : inside ≤ R.card * 2 := by
      calc
        _ ≤ ∑ _ ∈ R, 2 := Finset.sum_le_sum maxTwo
        _ = _ := by simp
    omega

end W868.FiveFace

#print axioms W868.FiveFace.sum_incidence
#print axioms W868.FiveFace.near_bound
#print axioms W868.FiveFace.five_face_count

namespace W868.FiveFace

open SimpleGraph

variable {X : Type*} [DecidableEq X]

def Fold (F : Finset (Finset X)) : Prop :=
  ∃ c : X → Fin 3, ∀ t ∈ F, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x ≠ c y

def shadow (F : Finset (Finset X)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ t ∈ F, x ∈ t ∧ y ∈ t
  symm := ⟨fun _ _ h => by
    obtain ⟨n, t, ht, hx, hy⟩ := h
    exact ⟨n.symm, t, ht, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- This separates the incidence argument from the sole graph-geometric
input: every subfamily using at most nine labels already folds. -/
theorem five_faces_of_nine_labels [Fintype X] (F : Finset (Finset X)) (few : F.card ≤ 5)
    (arity : ∀ t ∈ F, t.card = 3)
    (small : ∀ R ⊆ F, (R.biUnion id).card ≤ 9 → Fold R) : Fold F := by
  classical
  let G := shadow F
  suffices good : G.Colorable 3 by
    obtain ⟨c⟩ := good
    exact ⟨c, fun t ht x hx y hy ne => c.valid ⟨ne, t, ht, hx, hy⟩⟩
  by_contra bad
  obtain ⟨s, hard, deletions⟩ := W868.CriticalRemainder.exists_critical_remainder_succ G 2 bad
  let H := G.induce (s : Set X)
  let R := F.filter fun t => 2 ≤ (t ∩ s).card
  have sub : R ⊆ F := Finset.filter_subset _ _
  have inR {t : Finset X} {x y : X} (ht : t ∈ F) (xs : x ∈ s) (ys : y ∈ s)
      (xt : x ∈ t) (yt : y ∈ t) (ne : x ≠ y) : t ∈ R := by
    exact Finset.mem_filter.mpr ⟨ht, Finset.one_lt_card.mpr
      ⟨x, Finset.mem_inter.mpr ⟨xt, xs⟩, y, Finset.mem_inter.mpr ⟨yt, ys⟩, ne⟩⟩
  have minimum (x : X) (hx : x ∈ s) : 3 ≤ (near s R x).card := by
    let u : (s : Set X) := ⟨x,hx⟩
    obtain ⟨_, _, _, low⟩ := deletions u
    let toLabel (y : H.neighborSet u) : ↥(near s R x) := by
      refine ⟨y.val.val, ?_⟩
      let v : (s : Set X) := y.val
      have edge : G.Adj x v.val := y.property
      obtain ⟨ne, t, ht, xt, vt⟩ := edge
      have hr : t ∈ R := inR ht hx v.property xt vt ne
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨hr,xt⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_inter.mpr ⟨vt, v.property⟩⟩
    have inj : Function.Injective toLabel := by
      intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg (fun q : ↥(near s R x) => q.val) eq))
    have lim := Nat.card_le_card_of_injective toLabel inj
    have bound : Nat.card (H.neighborSet u) ≤ (near s R x).card := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using lim
    exact low.trans bound
  have relevant (t : Finset X) (ht : t ∈ R) : 2 ≤ (t ∩ s).card :=
    (Finset.mem_filter.mp ht).2
  rcases five_face_count s R ((Finset.card_le_card sub).trans few)
      (fun t ht => arity t (sub ht)) relevant minimum with tiny | cap
  · have bound : Fintype.card ↥(s : Set X) ≤ 3 := by simpa using tiny
    let idx : ↥(s : Set X) ↪ Fin 3 :=
      (Fintype.equivFin ↥(s : Set X)).toEmbedding.trans (Fin.castLEEmb bound)
    exact hard ⟨SimpleGraph.Coloring.mk idx (fun {x y} xy h => xy.ne (idx.injective h))⟩
  · obtain ⟨c, proper⟩ := small R sub cap
    apply hard
    refine ⟨SimpleGraph.Coloring.mk (fun x : (s : Set X) => c x.val) ?_⟩
    intro x y xy
    obtain ⟨ne, t, ht, xt, yt⟩ := xy
    exact proper t (inR ht x.property y.property xt yt ne) x.val xt y.val yt ne

end W868.FiveFace

#print axioms W868.FiveFace.five_faces_of_nine_labels

namespace W868.FiveFace

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Actual, nondegenerate graph triangle with labels its three unordered sides. -/
def IsEdgeTriangle (t : Finset (Sym2 V)) : Prop :=
  ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ t = {s(x,y),s(y,z),s(z,x)}

theorem triangle_card {t : Finset (Sym2 V)} (h : IsEdgeTriangle t) : t.card = 3 := by
  obtain ⟨x,y,z,xy,yz,zx,rfl⟩ := h
  have a : s(x,y) ≠ s(y,z) := by grind [Sym2.eq_iff]
  have b : s(x,y) ≠ s(z,x) := by grind [Sym2.eq_iff]
  have c : s(y,z) ≠ s(z,x) := by grind [Sym2.eq_iff]
  simp [a,b,c]

/-- Make a graph from the *union* of all sides; no assumption that the
ambient graph itself has few edges is used. -/
theorem fold_of_nine_sides [Fintype V] (R : Finset (Finset (Sym2 V)))
    (faces : ∀ t ∈ R, IsEdgeTriangle t) (cap : (R.biUnion id).card ≤ 9) : Fold R := by
  classical
  let U := R.biUnion id
  let H := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
  have sub : H.edgeSet ⊆ (U : Set (Sym2 V)) := by
    rw [show H.edgeSet = (U : Set (Sym2 V)) \ Sym2.diagSet from edgeSet_fromEdgeSet _]
    exact fun _ h => h.1
  let into (e : H.edgeSet) : ↥U := ⟨e.val,sub e.property⟩
  have inj : Function.Injective into := fun _ _ h => Subtype.ext (congrArg (fun q : ↥U => q.val) h)
  have lim := Nat.card_le_card_of_injective into inj
  have bounds : Nat.card H.edgeSet ≤ U.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using lim
  obtain ⟨paint, symm, tri⟩ := W868.NineEdgeColour.folds_all_triangles H (bounds.trans cap)
  let col : Sym2 V → Fin 3 := Sym2.lift ⟨paint,symm⟩
  refine ⟨col, ?_⟩
  intro t ht
  obtain ⟨x,y,z,xy,yz,zx,rfl⟩ := faces t ht
  have member {q : Sym2 V} (hq : q ∈ ({s(x,y),s(y,z),s(z,x)} : Finset (Sym2 V))) :
      q ∈ U := Finset.mem_biUnion.mpr ⟨_, ht, hq⟩
  have exy : H.Adj x y := ⟨member (by simp),xy⟩
  have eyz : H.Adj y z := ⟨member (by simp),yz⟩
  have ezx : H.Adj z x := ⟨member (by simp),zx⟩
  obtain ⟨ab,bc,ca⟩ := tri x y z exy eyz ezx
  intro a ha b hb ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | exact ab | exact ab.symm | exact bc | exact bc.symm |
      exact ca | exact ca.symm

/-- The lower half of the sharp six-constraint threshold, uniform over
every finite vertex set and every family of actual graph triangles. -/
theorem five_graph_triangles_fold [Fintype V] (F : Finset (Finset (Sym2 V)))
    (faces : ∀ t ∈ F, IsEdgeTriangle t) (few : F.card ≤ 5) : Fold F := by
  apply five_faces_of_nine_labels F few (fun t ht => triangle_card (faces t ht))
  exact fun R sub cap => fold_of_nine_sides R (fun t ht => faces t (sub ht)) cap

end W868.FiveFace

#print axioms W868.FiveFace.triangle_card
#print axioms W868.FiveFace.fold_of_nine_sides
#print axioms W868.FiveFace.five_graph_triangles_fold

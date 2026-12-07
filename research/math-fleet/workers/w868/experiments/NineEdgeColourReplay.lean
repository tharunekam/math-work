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

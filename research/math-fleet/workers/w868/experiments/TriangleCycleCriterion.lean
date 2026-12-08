import Mathlib
import W868Draft.OnlineHistories
import W868Draft.HyperforestEscape
import W868Draft.TriangleParity
import W868Draft.TriangleCycleCompactness

/-! # The finite even-incidence triangle criterion for countable triangle-free edge covers. -/

namespace W868.TriangleCycleGraph

open W868.TracePrecolouring

variable {V : Type*} [LinearOrder V]

/-- An increasing triple gives one representative for each graph triangle. -/
structure Triangle (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  ab : a < b
  bc : b < c
  A : G.Adj a b
  B : G.Adj a c
  C : G.Adj b c

def edges {G : SimpleGraph V} (t : Triangle G) : Finset (V × V) :=
  {(t.a,t.b), (t.a,t.c), (t.b,t.c)}

theorem edges_nonempty {G : SimpleGraph V} (t : Triangle G) : (edges t).Nonempty :=
  ⟨(t.a,t.b), by simp [edges]⟩

/-- Every triangle has even incidence at an arbitrary vertex. -/
def incidence (v : V) (e : V × V) : ZMod 2 :=
  if e.1 = v ∨ e.2 = v then 1 else 0

theorem even_at_vertex {G : SimpleGraph V} (t : Triangle G) (v : V) :
    ∑ e ∈ edges t, incidence v e = 0 := by
  have ab := t.ab.ne
  have bc := t.bc.ne
  have ac := (t.ab.trans t.bc).ne
  have h₁ : (t.a,t.b) ∉ ({(t.a,t.c),(t.b,t.c)} : Finset (V × V)) := by simp [ab,bc]
  have h₂ : (t.a,t.c) ∉ ({(t.b,t.c)} : Finset (V × V)) := by simp [ab]
  rw [edges, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
  by_cases av : t.a = v <;> by_cases bv : t.b = v <;> by_cases cv : t.c = v <;>
    simp_all [incidence] <;> decide

/-- The endpoint parity functional vanishes on every face and detects each actual edge. -/
theorem separate_edge {G : SimpleGraph V} (t : Triangle G) (e : V × V) (_ : e ∈ edges t) :
    ∃ w : V × V → ZMod 2, w e ≠ 0 ∧ ∀ q : Triangle G, ∑ y ∈ edges q, w y = 0 := by
  exact ⟨incidence e.1, by simp [incidence], fun q => even_at_vertex q e.1⟩

/-- Uncoverability can be tested on unoriented graph edges represented by increasing
pairs. Every colouring of these pairs then has a monochromatic increasing triangle. -/
theorem uncovered_iff (G : SimpleGraph V) :
    ¬ Covered G ↔ ∀ f : V × V → ℕ, ∃ t : Triangle G, ∃ n, ∀ e ∈ edges t, f e = n := by
  classical
  constructor
  · intro uncovered f
    by_contra none
    let col (x y : V) := f (min x y,max x y)
    have sym (x y : V) : col x y = col y x := by simp only [col,min_comm x y,max_comm x y]
    apply uncovered
    refine ⟨col,sym,?_⟩
    intro x y z n xy xz yz p q s
    have inc {a b c : V} (ab : a < b) (bc : b < c) (A : G.Adj a b)
        (B : G.Adj a c) (C : G.Adj b c) (u : col a b = n) (v : col a c = n)
        (w : col b c = n) : False := by
      let t : Triangle G := ⟨a,b,c,ab,bc,A,B,C⟩
      apply none
      refine ⟨t,n,?_⟩
      intro e he
      simp only [edges,t,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simpa [col,min_eq_left ab.le,max_eq_right ab.le] using u
      · simpa [col,min_eq_left (ab.trans bc).le,max_eq_right (ab.trans bc).le] using v
      · simpa [col,min_eq_left bc.le,max_eq_right bc.le] using w
    have p' := (sym y x).trans p
    have q' := (sym z x).trans q
    have s' := (sym z y).trans s
    rcases lt_or_gt_of_ne xy.ne with a|a <;> rcases lt_or_gt_of_ne xz.ne with b|b <;>
      rcases lt_or_gt_of_ne yz.ne with c|c <;> first
      | exact inc a c xy xz yz p q s
      | exact inc b c xz xy yz.symm q p s'
      | exact inc a b xy.symm yz xz p' s q
      | exact inc c b yz xy.symm xz.symm s p' q'
      | exact inc b a xz.symm yz.symm xy q' s' p
      | exact inc c a yz.symm xz.symm xy.symm s' q' p'
  · rintro all ⟨col,good⟩
    obtain ⟨t,n,mono⟩ := all (fun e => col e.1 e.2)
    exact good.noTri _ _ _ n t.A t.B t.C (mono (t.a,t.b) (by simp [edges]))
      (mono (t.a,t.c) (by simp [edges])) (mono (t.b,t.c) (by simp [edges]))


/-- A finite acyclic triangle family inherits the strict Hall inequality on
each of its subfamilies and hence admits a single splitting two-colouring. -/
theorem finite_split (G : SimpleGraph V) (s : Finset (Triangle G))
    (indep : ∀ u ⊆ s, (∀ e : V × V, Even ((u.filter fun t => e ∈ edges t).card)) → u = ∅) :
    ∃ b : V × V → Fin 2, ∀ t ∈ s, W868.TriangleCycle.Split edges b t := by
  classical
  let face (i : ↥s) := edges i.val
  let emb : (↥s) ↪ Triangle G := ⟨Subtype.val,Subtype.val_injective⟩
  have independent (a : Finset (↥s))
      (even : ∀ e, Even ((a.filter fun i => e ∈ face i).card)) : a = ∅ := by
    have sub : a.map emb ⊆ s := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
      exact i.property
    have filter_eq (e : V × V) :
        (a.map emb).filter (fun t => e ∈ edges t) = (a.filter fun i => e ∈ face i).map emb := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_map]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,he⟩
        exact ⟨i,⟨hi,he⟩,rfl⟩
      · rintro ⟨i,⟨hi,he⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,he⟩
    have zero := indep (a.map emb) sub (fun e => by simpa only [filter_eq,Finset.card_map] using even e)
    exact Finset.map_eq_empty.mp zero
  have separate (i : ↥s) (e : V × V) (he : e ∈ face i) :
      ∃ w : V × V → ZMod 2, w e ≠ 0 ∧ ∀ j : ↥s, ∑ y ∈ face j, w y = 0 := by
    obtain ⟨w,nonzero,flat⟩ := separate_edge i.val e he
    exact ⟨w,nonzero,fun j => flat j.val⟩
  obtain ⟨b,hb⟩ := W868.HyperforestEscape.bicolour_of_strict_hall face
    (W868.TriangleParity.strict_hall face (fun i => edges_nonempty i.val) independent separate)
  exact ⟨b,fun t ht => hb ⟨t,ht⟩⟩

/-- In any graph, failure of the official countable cover is exactly the
Ramsey property for the full edge support of a finite triangle 2-cycle. -/
theorem official_uncovered_iff_closed (G : SimpleGraph V) :
    ¬ Erdos595.IsCountableUnionOfTriangleFree G ↔
      ∀ f : V × V → ℕ, ∃ s : Finset (Triangle G), ∃ k,
        W868.TriangleCycle.Closed edges s ∧ ∀ t ∈ s, W868.TriangleCycle.Mono edges f k t := by
  rw [← W868.OnlineHistories.covers_iff G]
  exact (uncovered_iff G).trans (W868.TriangleCycle.countable_iff_closed edges (finite_split G))

/-- The original existence problem is equivalent, universe for universe, to
requiring an entire monochromatic finite triangular 2-cycle in every colouring. -/
theorem original_iff_closed_cycles.{u} :
    (∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    ∃ (V : Type u) (_ : Infinite V) (o : LinearOrder V) (G : SimpleGraph V),
      letI : LinearOrder V := o
      G.CliqueFree 4 ∧ ∀ f : V × V → ℕ, ∃ s : Finset (Triangle G), ∃ k,
        W868.TriangleCycle.Closed edges s ∧ ∀ t ∈ s, W868.TriangleCycle.Mono edges f k t := by
  constructor
  · rintro ⟨V,inf,G,free,no⟩
    let o : LinearOrder V := IsWellOrder.linearOrder (WellOrderingRel : V → V → Prop)
    exact ⟨V,inf,o,G,free,(official_uncovered_iff_closed G).1 no⟩
  · rintro ⟨V,inf,o,G,free,cycles⟩
    let _ : LinearOrder V := o
    exact ⟨V,inf,G,free,(official_uncovered_iff_closed G).2 cycles⟩

end W868.TriangleCycleGraph

#print axioms W868.TriangleCycleGraph.edges_nonempty
#print axioms W868.TriangleCycleGraph.even_at_vertex
#print axioms W868.TriangleCycleGraph.separate_edge
#print axioms W868.TriangleCycleGraph.uncovered_iff
#print axioms W868.TriangleCycleGraph.finite_split
#print axioms W868.TriangleCycleGraph.official_uncovered_iff_closed
#print axioms W868.TriangleCycleGraph.original_iff_closed_cycles

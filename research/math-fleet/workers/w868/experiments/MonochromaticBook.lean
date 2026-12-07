import W868Draft.TriangleDerivative

namespace W868.TriangleBlocks

open SimpleGraph

/-- The spanning subgraph of a single edge colour. -/
def colourClass {V : Type*} (G : SimpleGraph V) (colour : Sym2 V → ℕ)
    (n : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ colour s(x,y) = n
  symm := ⟨fun x y e => ⟨e.1.symm, by simpa only [show s(y,x) = s(x,y) from Sym2.eq_swap] using e.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem ramsey_colour_class {V : Type*} (G : SimpleGraph V)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (colour : Sym2 V → ℕ) :
    ∃ n, ¬ Erdos595.IsCountableUnionOfTriangleFree (colourClass G colour n) := by
  by_contra! all
  exact hard (cover_of_countable_layers G (colourClass G colour)
    (fun x y edge => ⟨colour s(x,y),edge,rfl⟩) all)

/-- A book consists of the triangles sharing a single spine. This predicate
requires more pages than there are infinite binary sequences. -/
def HasLargeBook {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ x y, G.Adj x y ∧ ¬ Nonempty (G.commonNeighbors x y ↪ (ℕ → Bool))

theorem book_of_ramsey {V : Type*} (G : SimpleGraph V)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) : HasLargeBook G := by
  by_contra h
  apply hard
  apply cover_of_few_triangles
  intro x y edge
  exact Classical.byContradiction (fun large => h ⟨x,y,edge,large⟩)

/-- For every graph, forcing a monochromatic triangle in every countable
edge colouring is equivalent to forcing a monochromatic book with more than
continuum many pages. In a K₄-free graph the pages' tips are independent. -/
theorem ramsey_iff_monochromatic_large_book {V : Type*} (G : SimpleGraph V) :
    (¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
      ∀ colour : Sym2 V → ℕ, ∃ n, HasLargeBook (colourClass G colour n) := by
  classical
  constructor
  · intro hard colour
    obtain ⟨n,hn⟩ := ramsey_colour_class G hard colour
    exact ⟨n,book_of_ramsey _ hn⟩
  · rintro forces ⟨H,free,union⟩
    let colour (e : Sym2 V) := if h : ∃ n, e ∈ (H n).edgeSet then h.choose else 0
    have inside {x y : V} (edge : G.Adj x y) : (H (colour s(x,y))).Adj x y := by
      have available : ∃ n, s(x,y) ∈ (H n).edgeSet := by
        rw [union,SimpleGraph.iSup_adj] at edge
        exact edge
      change s(x,y) ∈ (H (if h : ∃ n, s(x,y) ∈ (H n).edgeSet then h.choose else 0)).edgeSet
      split
      next h => exact h.choose_spec
      next h => exact (h available).elim
    obtain ⟨n,x,y,spine,large⟩ := forces colour
    have lift {a b : V} (edge : (colourClass G colour n).Adj a b) : (H n).Adj a b :=
      edge.2 ▸ inside edge.1
    have empty (z : (colourClass G colour n).commonNeighbors x y) : False :=
      free n {x,y,z.val}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨lift spine,lift z.property.1,lift z.property.2⟩)
    exact large ⟨⟨fun z => (empty z).elim,fun {a _} _ => (empty a).elim⟩⟩

/-- One colour works simultaneously for all countable stages of any specified
well-order; each surviving monochromatic stage still contains a large book. -/
theorem monochromatic_books_at_countable_stages {I V : Type*} [LinearOrder I] [WellFoundedLT I]
    (G : SimpleGraph V) (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G)
    (colour : Sym2 V → ℕ) : ∃ n, ∀ i : I, Countable (Set.Iio i) →
      HasLargeBook (stage (colourClass G colour n) i) := by
  obtain ⟨n,hn⟩ := ramsey_colour_class G hard colour
  refine ⟨n,fun i hi => ?_⟩
  exact book_of_ramsey _ (ramsey_survives_countable_stage _ hn i)

end W868.TriangleBlocks

#print axioms W868.TriangleBlocks.ramsey_iff_monochromatic_large_book
#print axioms W868.TriangleBlocks.monochromatic_books_at_countable_stages

import RayFiniteFiber
import OrdinalForestLabels

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- A finite ordinal label together with a choice of some of its subsets.
The chosen subsets specify the neighbors among its ancestors. -/
abbrev MaskedLabel (A : Type) [LinearOrder A] := (s : Finset A) × ↥(s.powerset.powerset)

/-- The lower vertex of a comparable pair decides whether their edge exists. -/
def maskedOrdinalGraph (A : Type) [LinearOrder A] : SimpleGraph (MaskedLabel A) where
  Adj x y := x.1 ≠ y.1 ∧
    ((FiniteEndExtension x.1 y.1 ∧ y.1 ∈ x.2.val) ∨
     (FiniteEndExtension y.1 x.1 ∧ x.1 ∈ y.2.val))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem maskedOrdinalGraph_rayless (A : Type) [LinearOrder A] [WellFoundedLT A] :
    ¬ HasRay (maskedOrdinalGraph A) := by
  classical
  intro ray
  let F := finiteEndForest A
  apply finiteEndForest_no_infinite_chain A
  apply F.ray_iff_chain.mp
  apply hasRay_of_finite_fiber_map (maskedOrdinalGraph A) F.graph Sigma.fst _ _ ray
  · intro x y adj
    exact ⟨adj.1,adj.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  · intro s
    apply (Set.finite_range (fun p : ↥(s.powerset.powerset) => (⟨s,p⟩ : MaskedLabel A))).subset
    rintro ⟨t,p⟩ (rfl : t = s)
    exact ⟨p,rfl⟩

/-- Every graph contained in an end-extension comparability graph embeds
as an induced subgraph of the fixed masked graph on the same alphabet. -/
theorem embeds_induced_masked_graph {V A : Type} [LinearOrder A] (G : SimpleGraph V)
    (e : V ↪ Finset A) (comparable : ∀ {x y}, G.Adj x y →
      FiniteEndExtension (e x) (e y) ∨ FiniteEndExtension (e y) (e x)) :
    ∃ f : V ↪ MaskedLabel A, ∀ x y, (maskedOrdinalGraph A).Adj (f x) (f y) ↔ G.Adj x y := by
  classical
  let mask (x : V) := (e x).powerset.filter (fun s => ∃ y, e y = s ∧ G.Adj x y)
  have valid (x : V) : mask x ∈ (e x).powerset.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  let f (x : V) : MaskedLabel A := ⟨e x,mask x,valid x⟩
  have inj : Function.Injective f := fun _ _ eq => e.injective (congrArg Sigma.fst eq)
  have read (x y : V) : e y ∈ mask x ↔ e y ⊆ e x ∧ G.Adj x y := by
    simp only [mask,Finset.mem_filter,Finset.mem_powerset,EmbeddingLike.apply_eq_iff_eq]
    exact and_congr_right (fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨y,rfl,h⟩⟩)
  refine ⟨⟨f,inj⟩,fun x y => ⟨?_,?_⟩⟩
  · intro edge
    rcases edge.2 with h | h
    · exact ((read x y).mp h.2).2
    · exact ((read y x).mp h.2).2.symm
  · intro edge
    refine ⟨e.injective.ne edge.ne,?_⟩
    rcases comparable edge with h | h
    · exact Or.inl ⟨h,(read x y).mpr ⟨h.1,edge⟩⟩
    · exact Or.inr ⟨h,(read y x).mpr ⟨h.1,edge.symm⟩⟩

/-- A fixed rayless graph, given explicitly by finite subsets and masks,
contains an induced copy of every rayless graph on this many vertices. -/
theorem rayless_embeds_induced_universal {V : Type} [LinearOrder V] (G : SimpleGraph V)
    (no : ¬ HasRay G) : ∃ f : V ↪ MaskedLabel (Order.succ #V).ord.ToType,
    ∀ x y, (maskedOrdinalGraph (Order.succ #V).ord.ToType).Adj (f x) (f y) ↔ G.Adj x y := by
  obtain ⟨H,inc,noH,dom⟩ := rayless_dominating_completion G no
  obtain ⟨t,eq⟩ := forest_order_of_dominated_rayless H dom noH
  have chain : ¬ t.hasInfiniteChain := fun h => noH (eq ▸ t.ray_iff_chain.mpr h)
  obtain ⟨e,law⟩ := t.embeds_in_finite_end_forest chain
  apply embeds_induced_masked_graph G e
  intro x y edge
  have adj : t.graph.Adj x y := eq.symm ▸ inc edge
  exact adj.2.elim (fun h => Or.inl ((law x y).mpr h)) (fun h => Or.inr ((law y x).mpr h))

end OrdinalRay

#print axioms OrdinalRay.maskedOrdinalGraph
#print axioms OrdinalRay.maskedOrdinalGraph_rayless
#print axioms OrdinalRay.embeds_induced_masked_graph
#print axioms OrdinalRay.rayless_embeds_induced_universal

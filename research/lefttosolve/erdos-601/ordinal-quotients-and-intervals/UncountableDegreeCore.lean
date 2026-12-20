import LocallyCountableClassification

/-! # Vertices of uncountable degree in full suborders -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph

/-- In an unrestricted negative graph on a limit ordinal, every full
suborder contains a vertex with uncountably many neighbors *inside that
suborder*. Thus restricting to another full suborder cannot remove all
vertices of uncountable degree. -/
theorem high_degree_in_every_full_suborder {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {α : Ordinal.{0}} (lim : Order.IsSuccLimit α)
    (absent : α ∉ independentSpectrum G) (S : Set V) (full : typeLT S = α) :
    ∃ x : S, ¬ (((G.induce S).neighborSet x).Countable) := by
  classical
  by_contra! small
  have positive : LocallyCountablePartition α := fun H degree =>
    locally_countable_partition_at_limit α lim H degree
  rcases locally_countable_partition_on_model full positive (G.induce S) small with ray | copy
  · exact (rayless_comap G rayless Subtype.val Subtype.val_injective) ray
  · exact absent (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h) copy)

/-- When the whole order is additively principal, the vertices of
uncountable degree already have its full order type. -/
theorem high_degree_vertices_full_type {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {α : Ordinal.{0}} (lim : Order.IsSuccLimit α)
    (principal : Ordinal.IsPrincipal (· + ·) α) (size : typeLT V = α)
    (absent : α ∉ independentSpectrum G) :
    typeLT ({x : V | ¬ (G.neighborSet x).Countable} : Set V) = α := by
  classical
  let low := ({x : V | (G.neighborSet x).Countable} : Set V)
  have lowSize : typeLT low < α := by
    apply lt_of_le_of_ne ((Ordinal.type_set_le low).trans_eq size)
    intro eq
    obtain ⟨x, large⟩ := high_degree_in_every_full_suborder G rayless lim absent low eq
    exact large (x.property.preimage Subtype.val_injective)
  obtain zero | ⟨η, he⟩ := Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp principal
  · exact (lim.ne_bot zero).elim
  have universeSize : typeLT (Set.univ : Set V) = ω ^ η :=
    OMA.Erdos601EHM.typeLT_univ.trans (size.trans he.symm)
  have strip := OMA.Erdos601EHM.typeLT_sdiff_of_lt_omega0_opow universeSize (lowSize.trans_eq he.symm)
  have eq : (Set.univ : Set V) \ low = {x : V | ¬ (G.neighborSet x).Countable} := by
    ext x
    simp [low]
  exact (congrArg (fun T : Set V => typeLT T) eq).symm.trans (strip.trans he)

/-- The full-order conclusion holds inside every full suborder of the
same counterexample, with degrees measured anew in the induced graph. -/
theorem high_degree_full_inside_full_suborder {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {α : Ordinal.{0}} (lim : Order.IsSuccLimit α)
    (principal : Ordinal.IsPrincipal (· + ·) α) (absent : α ∉ independentSpectrum G)
    (S : Set V) (full : typeLT S = α) :
    typeLT ({x : S | ¬ ((G.induce S).neighborSet x).Countable} : Set S) = α := by
  apply high_degree_vertices_full_type (G.induce S) (rayless_comap G rayless Subtype.val Subtype.val_injective)
    lim principal full
  exact fun mem => absent (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h) mem)

/-- Delete the vertices with only countably many neighbors remaining in S. -/
def uncountableDegreeStep {V : Type} (G : SimpleGraph V) (S : Set V) : Set V :=
  {x | x ∈ S ∧ ¬ (G.neighborSet x ∩ S : Set V).Countable}

/-- Countability of the internal neighborhood agrees in the induced type
and in the corresponding subset of the ambient type. -/
theorem induced_neighbors_countable_iff {V : Type} (G : SimpleGraph V) (S : Set V) (x : S) :
    ((G.induce S).neighborSet x).Countable ↔ (G.neighborSet x.val ∩ S : Set V).Countable := by
  have eq : Subtype.val '' ((G.induce S).neighborSet x) = G.neighborSet x.val ∩ S := by
    ext v
    constructor
    · rintro ⟨y, edge, rfl⟩
      exact ⟨edge,y.property⟩
    · rintro ⟨edge, inside⟩
      exact ⟨⟨v,inside⟩,edge,rfl⟩
  constructor
  · intro small
    rw [← eq]
    exact small.image _
  · intro small
    have inc : (G.induce S).neighborSet x ⊆ (Subtype.val : S → V) ⁻¹' (G.neighborSet x.val ∩ S) := by
      intro y edge
      exact ⟨edge,y.property⟩
    exact (small.preimage (Subtype.val_injective : Function.Injective (Subtype.val : S → V))).mono inc

/-- The operation preserving only vertices of uncountable internal degree
preserves the full order type in every principal-limit counterexample. -/
theorem uncountableDegreeStep_full {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {α : Ordinal.{0}} (lim : Order.IsSuccLimit α)
    (principal : Ordinal.IsPrincipal (· + ·) α) (absent : α ∉ independentSpectrum G)
    (S : Set V) (full : typeLT S = α) : typeLT (uncountableDegreeStep G S) = α := by
  let H := ({x : S | ¬ ((G.induce S).neighborSet x).Countable} : Set S)
  have eq : uncountableDegreeStep G S = (Subtype.val : S → V) '' H := by
    ext v
    constructor
    · rintro ⟨inside, many⟩
      exact ⟨⟨v,inside⟩,fun ct => many ((induced_neighbors_countable_iff G S _).mp ct),rfl⟩
    · rintro ⟨x, many, rfl⟩
      exact ⟨x.property,fun ct => many ((induced_neighbors_countable_iff G S x).mpr ct)⟩
  rw [eq, OMA.Erdos601EHM.typeLT_image_strictMono (show StrictMono (Subtype.val : S → V) from fun _ _ h => h)]
  exact high_degree_full_inside_full_suborder G rayless lim principal absent S full

/-- Successive removals of vertices with countable internal degree. -/
def uncountableDegreeLayers {V : Type} (G : SimpleGraph V) : ℕ → Set V
  | 0 => Set.univ
  | n + 1 => uncountableDegreeStep G (uncountableDegreeLayers G n)

/-- Every finite stage of uncountable-degree pruning is still of the
entire order type in a principal-limit counterexample. Degrees are
recomputed inside the previous stage at each iteration. -/
theorem uncountableDegreeLayers_full {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {α : Ordinal.{0}} (lim : Order.IsSuccLimit α)
    (principal : Ordinal.IsPrincipal (· + ·) α) (size : typeLT V = α)
    (absent : α ∉ independentSpectrum G) (n : ℕ) : typeLT (uncountableDegreeLayers G n) = α := by
  induction n with
  | zero => exact OMA.Erdos601EHM.typeLT_univ.trans size
  | succ n ih => exact uncountableDegreeStep_full G rayless lim principal absent _ ih

/-- At a successor stage each surviving vertex has a neighbor at the
preceding stage outside any prescribed countable exceptional set. -/
theorem fresh_neighbor_in_prior_layer {V : Type} (G : SimpleGraph V) (n : ℕ) {x : V}
    (live : x ∈ uncountableDegreeLayers G (n+1)) (F : Set V) (small : F.Countable) :
    ∃ y ∈ uncountableDegreeLayers G n, G.Adj x y ∧ y ∉ F := by
  have many : ¬ (G.neighborSet x ∩ uncountableDegreeLayers G n : Set V).Countable := live.2
  obtain ⟨y, ⟨edge, inside⟩, fresh⟩ :=
    Set.not_subset.mp (fun sub => many (small.mono sub))
  exact ⟨y,inside,edge,fresh⟩

end OrdinalRay

#print axioms OrdinalRay.high_degree_in_every_full_suborder
#print axioms OrdinalRay.high_degree_vertices_full_type
#print axioms OrdinalRay.high_degree_full_inside_full_suborder
#print axioms OrdinalRay.uncountableDegreeStep
#print axioms OrdinalRay.induced_neighbors_countable_iff
#print axioms OrdinalRay.uncountableDegreeStep_full
#print axioms OrdinalRay.uncountableDegreeLayers
#print axioms OrdinalRay.uncountableDegreeLayers_full
#print axioms OrdinalRay.fresh_neighbor_in_prior_layer

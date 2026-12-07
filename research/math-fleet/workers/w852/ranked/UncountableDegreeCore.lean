import LocallyCountableClassification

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

end OrdinalRay

#print axioms OrdinalRay.high_degree_in_every_full_suborder
#print axioms OrdinalRay.high_degree_vertices_full_type
#print axioms OrdinalRay.high_degree_full_inside_full_suborder

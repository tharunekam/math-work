import PrescribedRowProfiles

/-! # Independent row sections retaining their order type -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- On a prescribed family of initial-ordinal type, the exact width criterion
guarantees its original order type as well as its original cardinality. -/
theorem prescribed_initial_row_order_iff {I : Type} [LinearOrder I] [WellFoundedLT I]
    (V : I → Type) (J : Set I) (initial : typeLT J = (#J).ord) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G → ∃ S : Set I,
      S ⊆ J ∧ typeLT S = typeLT J ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    fullRowCriterion (fun j : J => V j.val) := by
  rw [← prescribed_full_row_profile_iff]
  constructor
  · intro force G ray
    obtain ⟨S,sub,ord,ind⟩ := force G ray
    exact ⟨S,sub,by simpa only [Ordinal.card_type] using congrArg Ordinal.card ord,ind⟩
  · intro force G ray
    obtain ⟨S,sub,full,ind⟩ := force G ray
    let f : (fun x y : S => x < y) ↪r (fun x y : J => x < y) := {
      toEmbedding := ⟨fun x => ⟨x.val,sub x.property⟩,fun _ _ h => Subtype.ext (congrArg (fun j : J => j.val) h)⟩
      map_rel_iff' := Iff.rfl }
    refine ⟨S,sub,le_antisymm (Ordinal.type_le_iff'.mpr ⟨f⟩) ?_,ind⟩
    rw [initial]
    exact Cardinal.ord_le.mpr (by simpa only [Ordinal.card_type] using full.ge)

/-- On pairwise noninteracting rows, independently chosen within-row
independent sets can be united without losing independence in the original graph. -/
theorem combine_independent_row_sections {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V))
    (S : Set I) (apart : (dependentRowInteraction G).IsIndepSet S)
    (U : ∀ i, Set (V i)) (inside : ∀ i ∈ S, (G.comap (Sigma.mk i)).IsIndepSet (U i)) :
    G.IsIndepSet {z | z.1 ∈ S ∧ z.2 ∈ U z.1} := by
  rintro ⟨i,x⟩ ⟨hi,hx⟩ ⟨j,y⟩ ⟨hj,hy⟩ ne edge
  by_cases ij : i = j
  · subst j
    exact inside i hi hx hy (fun eq => ne (congrArg (Sigma.mk i) eq)) edge
  · exact apart hi hj ij ⟨ij,x,y,edge⟩

/-- The order copy can be chosen once, before any within-row independent
sets are specified. Every such choice then gives an independent subset
of the original graph, including every choice of one point from each row. -/
theorem independent_sections_on_initial_rows {I : Type} [LinearOrder I] [WellFoundedLT I]
    (V : I → Type) (J : Set I) (initial : typeLT J = (#J).ord)
    (criterion : fullRowCriterion (fun j : J => V j.val)) (G : SimpleGraph (Sigma V))
    (ray : ¬ HasRay G) :
    ∃ S : Set I, S ⊆ J ∧ typeLT S = typeLT J ∧ ∀ U : ∀ i, Set (V i),
      (∀ i ∈ S, (G.comap (Sigma.mk i)).IsIndepSet (U i)) →
      G.IsIndepSet {z | z.1 ∈ S ∧ z.2 ∈ U z.1} := by
  obtain ⟨S,sub,ord,apart⟩ := (prescribed_initial_row_order_iff V J initial).mpr criterion G ray
  exact ⟨S,sub,ord,combine_independent_row_sections G S apart⟩

end OrdinalRay

#print axioms OrdinalRay.prescribed_initial_row_order_iff
#print axioms OrdinalRay.combine_independent_row_sections
#print axioms OrdinalRay.independent_sections_on_initial_rows

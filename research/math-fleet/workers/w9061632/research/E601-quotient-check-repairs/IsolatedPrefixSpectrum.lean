import IndependentSpectrum
import LexSumSubsetType

/-! Independent-set order types after adjoining an isolated initial segment. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph

/-- Place an ordered graph in the right summand and add isolated vertices
in the left summand. -/
def isolatedPrefixGraph (X : Type) {Y : Type} (G : SimpleGraph Y) : SimpleGraph (X ⊕ₗ Y) :=
  G.map (⟨fun y => toLex (Sum.inr y), fun _ _ eq => Sum.inr.inj eq⟩ : Y ↪ (X ⊕ₗ Y))

/-- Adding an isolated prefix of type a takes the downward closure of
the order types a+b for b in the original independent spectrum. -/
theorem isolated_prefix_spectrum {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (G : SimpleGraph Y) (ξ : Ordinal.{0}) :
    ξ ∈ independentSpectrum (isolatedPrefixGraph X G) ↔
      ∃ γ ∈ independentSpectrum G, ξ ≤ typeLT X + γ := by
  let l : X → X ⊕ₗ Y := fun x => toLex (Sum.inl x)
  let r : Y ↪ X ⊕ₗ Y := ⟨fun y => toLex (Sum.inr y), fun _ _ eq => Sum.inr.inj eq⟩
  have lm : StrictMono l := fun _ _ h => Sum.Lex.inl h
  have rm : StrictMono (fun y => r y) := fun _ _ h => Sum.Lex.inr h
  constructor
  · rintro ⟨S, free, rfl⟩
    let A := l ⁻¹' S
    let B := r ⁻¹' S
    refine ⟨typeLT B, ⟨B, (isIndepSet_iff G).mpr ?_, rfl⟩, ?_⟩
    · intro x hx y hy ne edge
      exact free hx hy (r.injective.ne ne) ((SimpleGraph.map_adj_apply (f := r)).mpr edge)
    · exact (lex_sum_subset_type S).le.trans (add_le_add_left (Ordinal.type_set_le A) _)
  · rintro ⟨γ, ⟨B, free, rfl⟩, small⟩
    apply independentSpectrum_lower _ small
    let A : Set X := Set.univ
    have noLeft (x : X) (z : X ⊕ₗ Y) : ¬ (isolatedPrefixGraph X G).Adj (l x) z := by
      intro edge
      obtain ⟨u, _, _, impossible, _⟩ := (SimpleGraph.map_adj r G (l x) z).mp edge
      change (Sum.inr u : X ⊕ Y) = Sum.inl x at impossible
      cases impossible
    refine ⟨l '' A ∪ r '' B, (isIndepSet_iff _).mpr ?_, ?_⟩
    · rintro _ (⟨a,_,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,_,rfl⟩ | ⟨b,hb,rfl⟩) ne edge
      · exact noLeft a _ edge
      · exact noLeft a _ edge
      · exact noLeft b _ edge.symm
      · exact free ha hb (fun eq => ne (congrArg r eq)) ((SimpleGraph.map_adj_apply (f := r)).mp edge)
    · have before : ∀ x ∈ l '' A, ∀ y ∈ r '' B, x < y := by
        rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
        exact Sum.Lex.sep a b
      rw [OMA.Erdos601EHM.typeLT_union_le_add before, OMA.Erdos601EHM.typeLT_image_strictMono lm,
        OMA.Erdos601EHM.typeLT_image_strictMono rm, OMA.Erdos601EHM.typeLT_univ]

/-- A full independent copy after appending the graph to isolated vertices
is equivalent to a full independent copy in the graph itself. -/
theorem isolated_prefix_full_iff {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (G : SimpleGraph Y) :
    typeLT (X ⊕ₗ Y) ∈ independentSpectrum (isolatedPrefixGraph X G) ↔
      typeLT Y ∈ independentSpectrum G := by
  rw [OMA.Erdos601EHM.typeLT_sumLex, isolated_prefix_spectrum]
  constructor
  · rintro ⟨γ, free, le⟩
    exact independentSpectrum_lower G (le_of_not_gt (fun lt => (add_lt_add_right lt _).not_ge le)) free
  · exact fun free => ⟨typeLT Y,free,le_rfl⟩

end OrdinalRay

#print axioms OrdinalRay.isolatedPrefixGraph
#print axioms OrdinalRay.isolated_prefix_spectrum
#print axioms OrdinalRay.isolated_prefix_full_iff

import RowGraphRepresentation

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph for a family of rows with individually prescribed vertex types. -/
def dependentRowInteraction {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V)) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : V i, ∃ y : V j, G.Adj ⟨i,x⟩ ⟨j,y⟩
  symm := ⟨fun _ _ ⟨ne,x,y,h⟩ => ⟨ne.symm,y,x,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each infinite row can cover edges by listing at most its own cardinality
of other rows, even when widths are unbounded or have small cofinality. -/
theorem dependent_row_small_lists {I : Type} {V : I → Type}
    (infinite : ∀ i, ℵ₀ ≤ #(V i)) (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ T : I → Set I, (∀ i, #(T i) ≤ #(V i)) ∧
      ∀ i j, (dependentRowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F, cover⟩ := finite_edge_lists_of_rayless G rayless
  let part (i : I) (v : V i) : Set I := Sigma.fst '' (F ⟨i,v⟩ : Set (Sigma V))
  let T (i : I) := ⋃ v : V i, part i v
  have small (i : I) : #(T i) ≤ #(V i) := by
    apply mk_iUnion_le_infinite_cardinal (infinite i) le_rfl
    intro v
    exact Cardinal.mk_image_le.trans
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F ⟨i,v⟩).finite_toSet).le.trans (infinite i))
  refine ⟨T,small,?_⟩
  rintro i j ⟨_,x,y,edge⟩
  rcases cover _ _ edge with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨x,⟨j,y⟩,h,rfl⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨y,⟨i,x⟩,h,rfl⟩)

/-- Every individually bounded cover is realized exactly on these specific
row types. The graph embeds in a disjoint union of stars. -/
theorem dependent_row_graph_iff {I : Type} {V : I → Type}
    (infinite : ∀ i, ℵ₀ ≤ #(V i)) (H : SimpleGraph I) :
    (∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H) ↔
    ∃ T : I → Set I, (∀ i, #(T i) ≤ #(V i)) ∧
      ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  constructor
  · rintro ⟨G, rayless, rfl⟩
    exact dependent_row_small_lists infinite G rayless
  · rintro ⟨T, small, cover⟩
    let enc (i : I) : T i ↪ V i := Classical.choice ((Cardinal.le_def _ _).mp (small i))
    let owner (i : I) (v : V i) : I := if h : ∃ j : T i, enc i j = v then h.choose.val else i
    have hit (i j : I) (h : j ∈ T i) : ∃ v : V i, owner i v = j := by
      let a : T i := ⟨j,h⟩
      have yes : ∃ b : T i, enc i b = enc i a := ⟨a,rfl⟩
      refine ⟨enc i a,?_⟩
      unfold owner
      split
      next ha => exact congrArg Subtype.val ((enc i).injective ha.choose_spec)
      next no => exact (no yes).elim
    let K := guardedRowStars (fun (_ : I) (a : Sigma V) => owner a.1 a.2) H.Adj
    have rayK : ¬ HasRay K := guardedRowStars_rayless _ _
    have card (i : I) : #(V i) = #(Option (V i)) := by
      rw [Cardinal.mk_option, Cardinal.add_one_eq (infinite i)]
    let d (i : I) : V i ≃ Option (V i) := (Cardinal.eq.mp (card i)).some
    let f (z : Sigma V) : I ×ₗ Option (Sigma V) :=
      toLex (z.1, (d z.1 z.2).map (Sigma.mk z.1))
    have inj : Function.Injective f := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij : i = j := congrArg (fun z : I ×ₗ Option (Sigma V) => (ofLex z).1) eq
      subst j
      have same := congrArg (fun z : I ×ₗ Option (Sigma V) => (ofLex z).2) eq
      apply congrArg (Sigma.mk i)
      apply (d i).injective
      exact Option.map_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) same
    let G := K.comap f
    have one {i j : I} (h : j ∈ T i) (adj : H.Adj i j) : (dependentRowInteraction G).Adj i j := by
      obtain ⟨v,hv⟩ := hit i j h
      refine ⟨adj.ne,(d i).symm (some v),(d j).symm none,?_⟩
      change K.Adj (toLex (i, ((d i) ((d i).symm (some v))).map (Sigma.mk i)))
        (toLex (j, ((d j) ((d j).symm none)).map (Sigma.mk j)))
      simp only [Equiv.apply_symm_apply, Option.map_none, Option.map_some]
      exact Or.inr ⟨rfl,⟨i,v⟩,rfl,hv,adj.symm⟩
    refine ⟨G,?_,?_⟩
    · rintro ⟨p, distinct, edges⟩
      exact rayK ⟨f ∘ p, inj.comp distinct, edges⟩
    · ext i j
      constructor
      · rintro ⟨_,x,y,edge⟩
        rcases edge with ⟨_,v,_,_,adj⟩ | ⟨_,v,_,_,adj⟩
        · exact adj
        · exact adj.symm
      · intro adj
        exact (cover i j adj).elim (fun h => one h adj) (fun h => (one h adj.symm).symm)

end OrdinalRay

#print axioms OrdinalRay.dependentRowInteraction
#print axioms OrdinalRay.dependent_row_small_lists
#print axioms OrdinalRay.dependent_row_graph_iff

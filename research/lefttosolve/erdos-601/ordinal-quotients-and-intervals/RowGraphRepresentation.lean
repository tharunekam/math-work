import CompleteRowInteractions
import CountableRowStars

namespace OrdinalRay

open Cardinal SimpleGraph Set
open scoped Cardinal

/-- Any graph whose edges are covered by lists of at most one row-width
can be represented exactly as the row interactions of a star forest. -/
theorem guarded_star_representation {I V : Type} (H : SimpleGraph I) (T : I → Set I)
    (small : ∀ i, #(T i) ≤ #V) (cover : ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j) :
    ∃ owner : I → V → I, rowInteraction (guardedRowStars owner H.Adj) = H := by
  classical
  let e (i : I) : T i ↪ V := Classical.choice ((Cardinal.le_def _ _).1 (small i))
  let owner (i : I) (v : V) := if h : ∃ j : T i, e i j = v then h.choose.val else i
  have hit (i j : I) (h : j ∈ T i) : ∃ v : V, owner i v = j := by
    let a : T i := ⟨j,h⟩
    have yes : ∃ b : T i, e i b = e i a := ⟨a,rfl⟩
    refine ⟨e i a,?_⟩
    unfold owner
    split
    next h => exact congrArg Subtype.val ((e i).injective h.choose_spec)
    next no => exact (no yes).elim
  let G := guardedRowStars owner H.Adj
  have one {i j : I} (h : j ∈ T i) (adj : H.Adj i j) : (rowInteraction G).Adj i j := by
    obtain ⟨v,hv⟩ := hit i j h
    exact ⟨adj.ne,some v,none,Or.inr ⟨rfl,v,rfl,hv,adj.symm⟩⟩
  refine ⟨owner,?_⟩
  ext i j
  constructor
  · rintro ⟨_,x,y,edge⟩
    rcases edge with ⟨_,v,_,_,adj⟩ | ⟨_,v,_,_,adj⟩
    · exact adj
    · exact adj.symm
  · intro adj
    exact (cover i j adj).elim (fun h => one h adj) (fun h => (one h adj.symm).symm)

/-- Exact characterization of the graphs which occur on prescribed rows of
infinite width. The condition only refers to sets of indices of rows. -/
theorem rayless_row_interaction_iff {I V : Type} (infinite : ℵ₀ ≤ #V) (H : SimpleGraph I) :
    (∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧ rowInteraction G = H) ↔
      ∃ T : I → Set I, (∀ i, #(T i) ≤ #V) ∧
        ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  constructor
  · rintro ⟨G,rayless,rfl⟩
    exact row_interaction_small_lists infinite le_rfl G rayless
  · rintro ⟨T,small,cover⟩
    obtain ⟨owner,exactGraph⟩ := guarded_star_representation H T small cover
    let K := guardedRowStars owner H.Adj
    have same : #(Option V) = #V := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_one_eq infinite
    obtain ⟨d⟩ : Nonempty (V ≃ Option V) := Cardinal.eq.mp same.symm
    let f (z : I ×ₗ V) : I ×ₗ Option V := toLex ((ofLex z).1,d (ofLex z).2)
    have inj : Function.Injective f := by
      intro x y eq
      apply ofLex.injective
      exact Prod.ext (congrArg (fun z : I ×ₗ Option V => (ofLex z).1) eq)
        (d.injective (congrArg (fun z : I ×ₗ Option V => (ofLex z).2) eq))
    refine ⟨K.comap f,?_,?_⟩
    · rintro ⟨p,distinct,edges⟩
      exact guardedRowStars_rayless owner H.Adj ⟨f ∘ p,inj.comp distinct,edges⟩
    · calc
        _ = rowInteraction K := by
          ext i j
          constructor
          · rintro ⟨ne,v,w,adj⟩
            exact ⟨ne,d v,d w,adj⟩
          · rintro ⟨ne,v,w,adj⟩
            refine ⟨ne,d.symm v,d.symm w,?_⟩
            change K.Adj (toLex (i,d (d.symm v))) (toLex (j,d (d.symm w)))
            simpa only [Equiv.apply_symm_apply] using adj
        _ = H := exactGraph

/-- Every graph on the prescribed index set is realizable at infinite row
width κ exactly up to the sharp successor bound for complete interactions. -/
theorem all_row_graphs_realizable_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧ rowInteraction G = H) ↔
      #I ≤ Order.succ (#V) := by
  constructor
  · intro all
    obtain ⟨G,rayless,full⟩ := all ⊤
    apply (rayless_complete_rows_iff infinite).mp
    refine ⟨G,rayless,?_⟩
    intro i j ne
    have edge : (rowInteraction G).Adj i j := by simpa only [full] using
      (show (⊤ : SimpleGraph I).Adj i j from ne)
    exact edge.2
  · intro bound H
    obtain ⟨G,rayless,full⟩ := (rayless_complete_rows_iff infinite).mpr bound
    obtain ⟨T,small,cover⟩ := row_interaction_small_lists infinite le_rfl G rayless
    apply (rayless_row_interaction_iff infinite H).mpr
    exact ⟨T,small,fun i j adj => cover i j ⟨adj.ne,full i j adj.ne⟩⟩

end OrdinalRay

#print axioms OrdinalRay.guarded_star_representation
#print axioms OrdinalRay.rayless_row_interaction_iff

#print axioms OrdinalRay.all_row_graphs_realizable_iff

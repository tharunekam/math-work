import RaylessRowCliqueBound
import SuccessorStarRows

namespace OrdinalRay

open Cardinal SimpleGraph Set
open scoped Cardinal

/-- Exact criterion for realizing all crossings on rows of a prescribed
infinite cardinal size, with arbitrary fixed index and vertex types. -/
theorem rayless_complete_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))) ↔
      #I ≤ Order.succ (#V) := by
  classical
  constructor
  · rintro ⟨G,rayless,cross⟩
    have clique : (rowInteraction G).IsClique Set.univ := by
      intro i _ j _ ne
      exact ⟨ne,cross i j ne⟩
    simpa only [Cardinal.mk_univ] using
      interacting_clique_cardinal_bound infinite le_rfl G rayless Set.univ clique
  · intro bound
    let κ := #V
    let U := (Order.succ κ).ord.ToType
    let A := Option κ.ord.ToType
    have ucard : #U = Order.succ κ := by simp [U]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (bound.trans ucard.ge)
    obtain ⟨d⟩ : Nonempty (V ≃ A) := Cardinal.eq.mp
      (infinite_cardinal_star_row_width infinite).symm
    obtain ⟨H,rayless,cross⟩ := successor_rows_complete_interactions κ
    let f (z : I ×ₗ V) : U ×ₗ A := toLex (e (ofLex z).1,d (ofLex z).2)
    have inj : Function.Injective f := by
      intro x y eq
      apply ofLex.injective
      exact Prod.ext (e.injective (congrArg (fun z : U ×ₗ A => (ofLex z).1) eq))
        (d.injective (congrArg (fun z : U ×ₗ A => (ofLex z).2) eq))
    refine ⟨H.comap f,?_,?_⟩
    · rintro ⟨p,distinct,edges⟩
      exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩
    · intro i j ne
      obtain ⟨x,y,edge⟩ := cross (e i) (e j) (fun eq => ne (e.injective eq))
      refine ⟨d.symm x,d.symm y,?_⟩
      change H.Adj (toLex (e i,d (d.symm x))) (toLex (e j,d (d.symm y)))
      simpa only [Equiv.apply_symm_apply] using edge

end OrdinalRay

#print axioms OrdinalRay.rayless_complete_rows_iff

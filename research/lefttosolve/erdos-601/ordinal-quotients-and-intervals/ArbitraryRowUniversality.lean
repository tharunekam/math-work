import MixedRowWidths

/-! # Universal crossing graphs for arbitrary row widths -/

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Restriction to chosen rows, with any rowwise change of coordinates,
preserves a complete crossing graph and the absence of rays. -/
theorem complete_row_restriction {I J : Type} {V : I → Type} {W : J → Type}
    (e : J ↪ I) (d : ∀ j, W j ≃ V (e j)) (G : SimpleGraph (Sigma V))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) :
    ∃ K : SimpleGraph (Sigma W), ¬ HasRay K ∧ dependentRowInteraction K = ⊤ := by
  let f (z : Sigma W) : Sigma V := ⟨e z.1,d z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) ((d i).injective (eq_of_heq (Sigma.mk.inj eq).2))
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    constructor
    · exact fun h => h.1
    · intro ne
      have hit : (dependentRowInteraction G).Adj (e i) (e j) := by
        rw [complete]; exact fun eq => ne (e.injective eq)
      obtain ⟨x,y,edge⟩ := hit.2
      refine ⟨ne,(d i).symm x,(d j).symm y,?_⟩
      change G.Adj ⟨e i,d i ((d i).symm x)⟩ ⟨e j,d j ((d j).symm y)⟩
      simpa only [Equiv.apply_symm_apply] using edge

/-- Complete realizability forces finite multiplicity at every positive finite
width and successor-cardinal multiplicity at each infinite width. -/
theorem complete_row_width_bounds {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) :
    (∀ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite) ∧
    ∀ μ, ℵ₀ ≤ μ → #({i | #(V i) = μ} : Set I) ≤ Order.succ μ := by
  classical
  constructor
  · intro k
    let J := {i | #(V i) = ((k+1 : ℕ) : Cardinal)}
    let e : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    let d (j : J) : Fin (k+1) ≃ V (e j) := (Cardinal.eq.mp (by simpa [e] using j.property.symm)).some
    obtain ⟨K,ray,cross⟩ := complete_row_restriction e d G rayless complete
    have finite := finite_width_clique_class (fun _ : J => k) K ray cross k
    have all : (Set.univ : Set J).Finite := by simpa using finite
    exact Cardinal.lt_aleph0_iff_set_finite.mp (Cardinal.lt_aleph0_iff_finite.mpr
      (Set.finite_univ_iff.mp all))
  · intro μ inf
    let J := {i | #(V i) = μ}
    let e : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    obtain ⟨K,ray,cross⟩ := complete_row_restriction e (fun j => Equiv.refl (V (e j))) G rayless complete
    obtain ⟨T,small,hit⟩ := dependent_row_small_lists (fun j : J => inf.trans_eq j.property.symm) K ray
    apply small_pair_lists_cardinal_bound inf T (fun j => (small j).trans_eq j.property)
    intro i j ne
    exact hit i j (by rw [cross]; exact ne)

/-- For arbitrary vertex types, every graph is realized exactly under the
width-class bounds, with empty rows possible only on subsingleton index sets. -/
theorem all_row_graphs_iff {I : Type} (V : I → Type) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H) ↔
    (Subsingleton I ∨ ∀ i, Nonempty (V i)) ∧
    (∀ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite) ∧
    ∀ μ, ℵ₀ ≤ μ → #({i | #(V i) = μ} : Set I) ≤ Order.succ μ := by
  classical
  constructor
  · intro all
    obtain ⟨G,ray,complete⟩ := all ⊤
    refine ⟨?_,complete_row_width_bounds G ray complete⟩
    rcases subsingleton_or_nontrivial I with trivial | nt
    · exact Or.inl trivial
    · right
      intro i
      obtain ⟨j,ne⟩ := exists_ne i
      have hit : (dependentRowInteraction G).Adj i j := by rw [complete]; exact ne.symm
      exact ⟨hit.2.choose⟩
  · rintro ⟨(trivial | pos),few,bound⟩ H
    · let _ : Subsingleton I := trivial
      refine ⟨⊥,?_,?_⟩
      · rintro ⟨p,_,edge⟩
        exact edge 0
      · ext i j
        exact ⟨fun x => (x.1 (Subsingleton.elim i j)).elim,
          fun x => (x.ne (Subsingleton.elim i j)).elim⟩
    · let E (i : I) := ∃ k : ℕ, #(V i) = ((k+1 : ℕ) : Cardinal)
      let f (i : I) : Option ℕ := if h : E i then some h.choose else none
      have marker (i : I) (k : ℕ) (hi : f i = some k) : #(V i) = ((k+1 : ℕ) : Cardinal) := by
        unfold f at hi
        split at hi
        next hex => exact (Option.some.inj hi) ▸ hex.choose_spec
        next => contradiction
      have large (i : I) (hi : f i = none) : ℵ₀ ≤ #(V i) := by
        by_contra! small
        let _ : Finite (V i) := Cardinal.lt_aleph0_iff_finite.mp small
        let _ : Fintype (V i) := Fintype.ofFinite _
        let _ : Nonempty (V i) := pos i
        have hp : 0 < Fintype.card (V i) := Fintype.card_pos
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
        have existsK : E i := ⟨k,by rw [Cardinal.mk_fintype,hk]⟩
        simp [f,existsK] at hi
      apply mixed_row_graph_suffices f (fun i k hi => (marker i k hi).ge)
        (fun k => (few k).subset (fun i h => marker i k h)) large _ H
      intro μ
      let A := {j : {i | f i = none} | #(V j.val) = μ}
      by_cases yes : A.Nonempty
      · obtain ⟨j,good⟩ := yes
        let g : A ↪ {i | #(V i) = μ} := ⟨fun x => ⟨x.val.val,x.property⟩,
          fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {i | #(V i) = μ} => z.val) h))⟩
        exact (Cardinal.mk_le_of_injective g.injective).trans (bound μ ((large j.val j.property).trans_eq good))
      · change #A ≤ Order.succ μ
        rw [Set.not_nonempty_iff_eq_empty.mp yes]
        simp

end OrdinalRay

#print axioms OrdinalRay.complete_row_restriction
#print axioms OrdinalRay.complete_row_width_bounds
#print axioms OrdinalRay.all_row_graphs_iff

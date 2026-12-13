import ArbitraryRowUniversality

/-! # Independent subfamilies of finite rows -/

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Choosing a subfamily takes the induced crossing graph on its indices. -/
theorem restrict_row_interactions {I J : Type} {V : I → Type} (e : J ↪ I)
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ K : SimpleGraph (Σ j, V (e j)), ¬ HasRay K ∧
      dependentRowInteraction K = (dependentRowInteraction G).comap e := by
  let f (z : Σ j, V (e j)) : Sigma V := ⟨e z.1,z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj eq).2)
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    exact ⟨fun h => ⟨fun eq => h.1 (e.injective eq),h.2⟩,
      fun h => ⟨fun eq => h.1 (congrArg e eq),h.2⟩⟩

/-- An infinite class of rows of a fixed positive finite width contains
infinitely many pairwise noninteracting whole rows in every rayless graph. -/
theorem infinite_independent_rows_of_finite_width {I : Type} {V : I → Type} (k : ℕ)
    (B : Set I) (many : B.Infinite) (size : ∀ i ∈ B, #(V i) = ((k+1 : ℕ) : Cardinal))
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ S : Set I, S ⊆ B ∧ S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S := by
  classical
  let _ : Infinite B := Set.infinite_coe_iff.mpr many
  let r : ℕ ↪ I := (Infinite.natEmbedding B).trans ⟨Subtype.val,Subtype.val_injective⟩
  have rb (n : ℕ) : r n ∈ B := (Infinite.natEmbedding B n).property
  let H := dependentRowInteraction G
  let col (n m : ℕ) : Bool := decide (H.Adj (r n) (r m))
  obtain ⟨v,c,vinj,same⟩ := homogeneous_pairs col
  let e : ℕ ↪ I := ⟨r ∘ v,r.injective.comp vinj⟩
  have below {n m : ℕ} (lt : n < m) : H.Adj (e n) (e m) ↔ c = true := by
    have h : decide (H.Adj (e n) (e m)) = c := same n m lt
    rw [← h,decide_eq_true_eq]
  have hom {n m : ℕ} (ne : n ≠ m) : H.Adj (e n) (e m) ↔ c = true := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact below lt
    · exact (H.adj_comm _ _).trans (below gt)
  cases hc : c with
  | false =>
    refine ⟨Set.range e,?_,Set.infinite_range_of_injective e.injective,?_⟩
    · rintro _ ⟨n,rfl⟩; exact rb (v n)
    · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne edge
      have eq := (hom (fun h => ne (congrArg e h))).mp edge
      simp [hc] at eq
  | true =>
    obtain ⟨K,ray,cross⟩ := restrict_row_interactions e G rayless
    have top : dependentRowInteraction K = ⊤ := by
      ext n m
      constructor
      · exact fun h => h.1
      · intro ne
        rw [cross]
        exact (hom ne).mpr hc
    let d (n : ℕ) : Fin (k+1) ≃ V (e n) :=
      (Cardinal.eq.mp (by simpa using (size (e n) (rb (v n))).symm)).some
    obtain ⟨K',ray',top'⟩ := complete_row_restriction (Function.Embedding.refl ℕ) d K ray top
    have finite := finite_width_clique_class (fun _ : ℕ => k) K' ray' top' k
    have small : (Set.univ : Set ℕ).Finite := by simpa using finite
    exact (Set.infinite_univ small).elim

/-- A finite nonempty width profile forces an infinite independent family
of whole rows exactly when some finite width is repeated infinitely often. -/
theorem finite_rows_force_infinite_independence_iff {I : Type} (a : I → ℕ) :
    (∀ G : SimpleGraph (Σ i, Fin (a i + 1)), ¬ HasRay G →
      ∃ S : Set I, S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    ∃ k : ℕ, {i | a i = k}.Infinite := by
  classical
  constructor
  · intro force
    by_contra! few
    obtain ⟨G,ray,cross⟩ := (all_finite_row_graphs_iff a).mpr few ⊤
    obtain ⟨S,inf,ind⟩ := force G ray
    have sub : S.Subsingleton := by
      intro i hi j hj
      by_contra ne
      exact ind hi hj ne (by rw [cross]; exact ne)
    exact inf sub.finite
  · rintro ⟨k,many⟩ G rayless
    obtain ⟨S,_,inf,ind⟩ := infinite_independent_rows_of_finite_width k {i | a i = k} many
      (fun i hi => by change a i = k at hi; simp [hi]) G rayless
    exact ⟨S,inf,ind⟩

end OrdinalRay

#print axioms OrdinalRay.restrict_row_interactions
#print axioms OrdinalRay.infinite_independent_rows_of_finite_width
#print axioms OrdinalRay.finite_rows_force_infinite_independence_iff

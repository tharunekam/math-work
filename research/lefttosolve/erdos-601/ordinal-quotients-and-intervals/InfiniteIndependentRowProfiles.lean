import FullFiniteRowIndependence

/-! # Profiles of infinite independent row families -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- If the rows in a prescribed set J all have at most μ points, more than μ⁺
of them force a pairwise noninteracting subfamily of cardinality #J. -/
theorem bounded_prescribed_rows_independent {I : Type} {V : I → Type} (μ : Cardinal.{0})
    (inf : ℵ₀ ≤ μ) (J : Set I) (width : ∀ i ∈ J, #(V i) ≤ μ) (big : Order.succ μ < #J)
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ A : Set I, A ⊆ J ∧ #A = #J ∧ (dependentRowInteraction G).IsIndepSet A := by
  classical
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  let part (i : I) (v : V i) := Sigma.fst '' (F ⟨i,v⟩ : Set (Sigma V))
  let T (i : I) : Set I := ⋃ v : V i, part i v
  have small (i : I) (hi : i ∈ J) : #(T i) ≤ μ := by
    apply mk_iUnion_le_infinite_cardinal inf (width i hi)
    intro v
    exact Cardinal.mk_image_le.trans
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F ⟨i,v⟩).finite_toSet).le.trans inf)
  let O := (#J).ord.ToType
  have sz : #O = #J := by simp [O]
  let e : O ≃ J := (Cardinal.eq.mp sz).some
  let q : O ↪ I := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let L (x : O) := q ⁻¹' T (q x)
  have narrow (x : O) : #(L x) ≤ μ := by
    let t : L x ↪ T (q x) := ⟨fun y => ⟨q y.val,y.property⟩,
      fun a b h => Subtype.ext (q.injective (congrArg (fun z : T (q x) => z.val) h))⟩
    exact (Cardinal.mk_le_of_injective t.injective).trans (small _ (e x).property)
  obtain ⟨B,large,free⟩ := hajnal_free_set_bounded μ (#J) inf big sz.ge L narrow
  have sub : q '' B ⊆ J := by rintro _ ⟨x,_,rfl⟩; exact (e x).property
  refine ⟨q '' B,sub,le_antisymm (Cardinal.mk_le_mk_of_subset sub)
    (large.trans_eq (Cardinal.mk_image_eq q.injective).symm),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne ⟨_,v,w,edge⟩
  have xy : x ≠ y := fun h => ne (congrArg q h)
  rcases cover _ _ edge with h | h
  · exact free x hx y hy xy (Set.mem_iUnion.mpr ⟨v,⟨q y,w⟩,h,rfl⟩)
  · exact free y hy x hx xy.symm (Set.mem_iUnion.mpr ⟨w,⟨q x,v⟩,h,rfl⟩)

/-- The exact width bounds allow all nonempty rows to cross one another
simultaneously, regardless of the number of empty rows present. -/
theorem realize_complete_nonempty_rows {I : Type} (V : I → Type)
    (few : ∀ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite)
    (bound : ∀ μ, ℵ₀ ≤ μ → #({i | #(V i) = μ} : Set I) ≤ Order.succ μ) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧
      ∀ i j, i ≠ j → Nonempty (V i) → Nonempty (V j) → (dependentRowInteraction G).Adj i j := by
  classical
  let N := {i : I | Nonempty (V i)}
  let W (j : N) := V j.val
  let inclusion (μ : Cardinal.{0}) : {j : N | #(W j) = μ} ↪ {i | #(V i) = μ} :=
    ⟨fun x => ⟨x.val.val,x.property⟩,fun x y h => Subtype.ext (Subtype.ext
      (congrArg (fun z : {i | #(V i) = μ} => z.val) h))⟩
  have small (k : ℕ) : {j : N | #(W j) = ((k+1 : ℕ) : Cardinal)}.Finite := by
    exact Cardinal.lt_aleph0_iff_set_finite.mp ((Cardinal.mk_le_of_injective
      (inclusion ((k+1 : ℕ) : Cardinal)).injective).trans_lt
      (Cardinal.lt_aleph0_iff_set_finite.mpr (few k)))
  obtain ⟨H,ray,complete⟩ := (all_row_graphs_iff W).mpr
    ⟨Or.inr (fun j => j.property),small,fun μ inf =>
      (Cardinal.mk_le_of_injective (inclusion μ).injective).trans (bound μ inf)⟩ ⊤
  let f (z : Sigma V) : Sigma W := ⟨⟨z.1,⟨z.2⟩⟩,z.2⟩
  have inj : Function.Injective f := by
    intro x y h
    exact congrArg (fun a : Sigma W => (⟨a.1.val,a.2⟩ : Sigma V)) h
  refine ⟨H.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact ray ⟨f ∘ p,inj.comp distinct,edge⟩
  · intro i j ne pi pj
    let a : N := ⟨i,pi⟩
    let b : N := ⟨j,pj⟩
    have step : (dependentRowInteraction H).Adj a b := by
      rw [complete]
      exact fun h => ne (congrArg Subtype.val h)
    obtain ⟨x,y,edge⟩ := step.2
    exact ⟨ne,x,y,edge⟩

/-- Arbitrary row types force infinitely many pairwise noninteracting rows
exactly when infinitely many rows are empty, infinitely many have a common
positive finite size, or more than μ⁺ rows have one common infinite size μ. -/
theorem infinite_independent_row_profile_iff {I : Type} (V : I → Type) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    {i : I | IsEmpty (V i)}.Infinite ∨
    (∃ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Infinite) ∨
    ∃ μ, ℵ₀ ≤ μ ∧ Order.succ μ < #({i | #(V i) = μ} : Set I) := by
  classical
  constructor
  · intro force
    by_contra none
    have empty : {i : I | IsEmpty (V i)}.Finite := by
      by_contra many
      exact none (Or.inl many)
    have few (k : ℕ) : {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite := by
      by_contra many
      exact none (Or.inr (Or.inl ⟨k,many⟩))
    have bound (μ : Cardinal.{0}) (inf : ℵ₀ ≤ μ) : #({i | #(V i) = μ} : Set I) ≤ Order.succ μ :=
      le_of_not_gt (fun big => none (Or.inr (Or.inr ⟨μ,inf,big⟩)))
    obtain ⟨G,ray,complete⟩ := realize_complete_nonempty_rows V few bound
    obtain ⟨S,many,ind⟩ := force G ray
    let T := {i ∈ S | Nonempty (V i)}
    have sub : T.Subsingleton := by
      intro i hi j hj
      by_contra ne
      exact ind hi.1 hj.1 ne (complete i j ne hi.2 hj.2)
    apply many ((empty.union sub.finite).subset _)
    intro i hi
    rcases isEmpty_or_nonempty (V i) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hi,h⟩
  · rintro (empty | ⟨k,many⟩ | ⟨μ,inf,big⟩) G ray
    · refine ⟨{i : I | IsEmpty (V i)},empty,?_⟩
      rintro i hi j _ _ ⟨_,v,_,_⟩
      exact hi.false v
    · obtain ⟨S,_,many',ind⟩ := infinite_independent_rows_of_finite_width k _ many
        (fun _ h => h) G ray
      exact ⟨S,many',ind⟩
    · obtain ⟨S,_,full,ind⟩ := bounded_prescribed_rows_independent μ inf
        {i | #(V i) = μ} (fun i hi => Eq.le hi) big G ray
      refine ⟨S,?_,ind⟩
      intro small
      exact (Cardinal.lt_aleph0_iff_set_finite.mpr small).not_ge
        (inf.trans ((Order.le_succ μ).trans (big.le.trans_eq full.symm)))

end OrdinalRay

#print axioms OrdinalRay.bounded_prescribed_rows_independent
#print axioms OrdinalRay.realize_complete_nonempty_rows
#print axioms OrdinalRay.infinite_independent_row_profile_iff

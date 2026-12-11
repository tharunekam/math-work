import InfiniteIndependentRowProfiles

/-! # Full row families of infinite width -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- A set of at most κ indices at every width below κ has at most κ
indices of width strictly below κ. -/
theorem small_union_of_width_fibers {I : Type} (w : I → Cardinal.{0}) (κ : Cardinal.{0})
    (inf : ℵ₀ ≤ κ) (bound : ∀ μ < κ, #({i | w i = μ} : Set I) ≤ κ) :
    #({i | w i < κ} : Set I) ≤ κ := by
  classical
  let U := κ.ord.ToType
  let r (x y : U) := x < y
  let m (x : U) := (Ordinal.typein r x).card
  have whole : Ordinal.type r = κ.ord := Ordinal.type_toType κ.ord
  have below (x : U) : m x < κ := Cardinal.lt_ord.mp ((Ordinal.typein_lt_type r x).trans_eq whole)
  have cover : {i | w i < κ} ⊆ ⋃ x : U, {i : I | w i = m x} := by
    intro i hi
    obtain ⟨x,hx⟩ := Ordinal.typein_surj r ((Cardinal.ord_lt_ord.mpr hi).trans_eq whole.symm)
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change w i = (Ordinal.typein r x).card
    rw [hx,Cardinal.card_ord]
  exact (Cardinal.mk_le_mk_of_subset cover).trans (mk_iUnion_le_infinite_cardinal inf
    (by simp [U]) _ (fun x => bound (m x) (below x)))

/-- A rayless example in which any independent family with two distinct rows
has uniformly bounded row sizes below the cardinality of the entire index set. -/
theorem realize_width_bounding_graph {I : Type} (V : I → Type) (inf : ∀ i, ℵ₀ ≤ #(V i)) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ ∀ S : Set I,
      (dependentRowInteraction G).IsIndepSet S → S.Nontrivial →
      ∃ μ < #I, ∀ i ∈ S, #(V i) ≤ μ := by
  classical
  let O := (#I).ord.ToType
  let e : I ≃ O := (Cardinal.eq.mp (by simp [O])).some
  let rank (i : I) := Ordinal.typein (fun x y : O => x < y) (e i)
  have before (i : I) : (rank i).card < #I := Cardinal.lt_ord.mp
    ((Ordinal.typein_lt_type (fun x y : O => x < y) (e i)).trans_eq (Ordinal.type_toType _))
  let T (i : I) : Set I := {j | rank j < (#(V i)).ord}
  have small (i : I) : #(T i) ≤ #(V i) := by
    let U := (#(V i)).ord.ToType
    let r (x y : U) := x < y
    have whole : Ordinal.type r = (#(V i)).ord := Ordinal.type_toType _
    let f (x : T i) : U := Ordinal.enum r ⟨rank x.val,(show rank x.val < (#(V i)).ord from x.property).trans_eq whole.symm⟩
    have key (x : T i) : Ordinal.typein r (f x) = rank x.val := Ordinal.typein_enum r _
    have inj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (e.injective (Ordinal.typein_injective _
        ((key x).symm.trans ((congrArg (Ordinal.typein r) h).trans (key y)))))
    exact (Cardinal.mk_le_of_injective inj).trans_eq (by simp [U])
  let H : SimpleGraph I := {
    Adj := fun i j => i ≠ j ∧ (j ∈ T i ∨ i ∈ T j)
    symm := ⟨fun _ _ ⟨ne,h⟩ => ⟨ne.symm,h.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨G,ray,cross⟩ := (dependent_row_graph_iff inf H).mpr ⟨T,small,fun _ _ h => h.2⟩
  refine ⟨G,ray,?_⟩
  intro S independent two
  obtain ⟨x,hx,y,hy,ne⟩ := two
  have stop {a b : I} (ha : a ∈ S) (hb : b ∈ S) (diff : a ≠ b) : #(V b) ≤ (rank a).card := by
    apply le_of_not_gt
    intro lt
    apply independent ha hb diff
    rw [cross]
    exact ⟨diff,Or.inr (Cardinal.lt_ord.mpr lt)⟩
  refine ⟨max (rank x).card (rank y).card,max_lt (before x) (before y),?_⟩
  intro i hi
  by_cases same : x = i
  · exact (stop hy hi (fun h => ne (same.trans h.symm))).trans (le_max_right _ _)
  · exact (stop hx hi same).trans (le_max_left _ _)

/-- On a successor-sized index set, rows of width at least the predecessor
can all be made pairwise interacting in a single rayless graph. -/
theorem realize_wide_rows_clique {I : Type} (V : I → Type) (inf : ∀ i, ℵ₀ ≤ #(V i))
    (κ : Cardinal.{0}) (size : #I ≤ Order.succ κ) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ ∀ i j, i ≠ j →
      κ ≤ #(V i) → κ ≤ #(V j) → (dependentRowInteraction G).Adj i j := by
  classical
  obtain ⟨L,small,cover⟩ := pair_lists_of_successor_bound κ size
  let T (i : I) : Set I := if κ ≤ #(V i) then L i else ∅
  let H : SimpleGraph I := {
    Adj := fun i j => i ≠ j ∧ κ ≤ #(V i) ∧ κ ≤ #(V j)
    symm := ⟨fun _ _ ⟨ne,h,k⟩ => ⟨ne.symm,k,h⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have narrow (i : I) : #(T i) ≤ #(V i) := by
    by_cases h : κ ≤ #(V i)
    · simpa [T,h] using (small i).trans h
    · simp [T,h]
  obtain ⟨G,ray,cross⟩ := (dependent_row_graph_iff inf H).mpr ⟨T,narrow,by
    rintro i j ⟨ne,hi,hj⟩
    simpa [T,hi,hj] using cover i j ne⟩
  exact ⟨G,ray,fun i j ne hi hj => cross ▸ (show H.Adj i j from ⟨ne,hi,hj⟩)⟩

/-- For infinite row types, every rayless graph has a full-cardinality
independent row family iff the indices are subsingleton or full cardinality
already occurs among widths bounded by one μ with μ⁺ strictly below #I. -/
theorem infinite_width_full_family_iff {I : Type} (V : I → Type) (inf : ∀ i, ℵ₀ ≤ #(V i)) :
    (∀ G : SimpleGraph (Sigma V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    #I ≤ 1 ∨ ∃ μ : Cardinal.{0}, ℵ₀ ≤ μ ∧ Order.succ μ < #I ∧
      #({i | #(V i) ≤ μ} : Set I) = #I := by
  classical
  constructor
  · intro force
    by_cases tiny : #I ≤ 1
    · exact Or.inl tiny
    right
    obtain ⟨G,ray,property⟩ := realize_width_bounding_graph V inf
    obtain ⟨S,full,ind⟩ := force G ray
    have two : S.Nontrivial := by
      by_contra h
      exact tiny (full ▸ Cardinal.mk_le_one_iff_set_subsingleton.mpr (Set.not_nontrivial_iff.mp h))
    obtain ⟨κ,lt,bounded⟩ := property S ind two
    obtain ⟨x,hx⟩ := two.nonempty
    have kinf : ℵ₀ ≤ κ := (inf x).trans (bounded x hx)
    by_cases big : Order.succ κ < #I
    · exact ⟨κ,kinf,big,le_antisymm (Cardinal.mk_set_le _)
        (full ▸ Cardinal.mk_le_mk_of_subset (show S ⊆ {i | #(V i) ≤ κ} from bounded))⟩
    have sz : #I = Order.succ κ := le_antisymm (le_of_not_gt big) (Order.succ_le_of_lt lt)
    obtain ⟨K,rk,clique⟩ := realize_wide_rows_clique V inf κ sz.le
    obtain ⟨A,large,ia⟩ := force K rk
    let low := {i | #(V i) < κ}
    let high := {i ∈ A | κ ≤ #(V i)}
    have sub : high.Subsingleton := by
      intro i hi j hj
      by_contra ne
      exact ia hi.1 hj.1 ne (clique i j ne hi.2 hj.2)
    have many : κ < #low := by
      apply lt_of_not_ge
      intro few
      have inc : A ⊆ low ∪ high := fun i hi =>
        (lt_or_ge (#(V i)) κ).elim Or.inl (fun h => Or.inr ⟨hi,h⟩)
      have sh : #high ≤ κ := (Cardinal.mk_le_one_iff_set_subsingleton.mpr sub).trans
        (Cardinal.one_le_aleph0.trans kinf)
      have bound := (Cardinal.mk_le_mk_of_subset inc).trans
        ((Cardinal.mk_union_le low high).trans ((add_le_add few sh).trans_eq (Cardinal.add_eq_self kinf)))
      exact (Order.lt_succ κ).not_ge ((large.trans sz) ▸ bound)
    have find : ∃ μ < κ, κ < #({i | #(V i) = μ} : Set I) := by
      by_contra! no
      exact many.not_ge (small_union_of_width_fibers (fun i => #(V i)) κ kinf no)
    obtain ⟨μ,ltμ,largeμ⟩ := find
    have ne : ({i | #(V i) = μ} : Set I).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at largeμ
      simp at largeμ
    obtain ⟨j,hj⟩ := ne
    have inc : {i | #(V i) = μ} ⊆ {i | #(V i) ≤ μ} := fun _ h => Eq.le h
    exact ⟨μ,(inf j).trans_eq hj,(Order.succ_lt_succ ltμ).trans_eq sz.symm,
      le_antisymm (Cardinal.mk_set_le _) (sz.trans_le ((Order.succ_le_of_lt largeμ).trans
        (Cardinal.mk_le_mk_of_subset inc)))⟩
  · rintro (tiny | ⟨μ,lower,big,size⟩) G ray
    · have sub : (Set.univ : Set I).Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp
        (by simpa using tiny)
      exact ⟨Set.univ,by simp,fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · obtain ⟨A,_,full,ind⟩ := bounded_prescribed_rows_independent μ lower
        {i | #(V i) ≤ μ} (fun _ h => h) (big.trans_eq size.symm) G ray
      exact ⟨A,full.trans size,ind⟩

end OrdinalRay

#print axioms OrdinalRay.small_union_of_width_fibers
#print axioms OrdinalRay.realize_width_bounding_graph
#print axioms OrdinalRay.realize_wide_rows_clique
#print axioms OrdinalRay.infinite_width_full_family_iff

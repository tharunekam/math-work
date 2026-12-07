import DependentRowInteractions

namespace OrdinalRay

open Set SimpleGraph Cardinal Ordinal
open scoped Cardinal

/-- A set with at most κ⁺ elements admits an orientation of every pair
with at most κ names on each outgoing list. -/
theorem pair_lists_of_successor_bound {I : Type} (κ : Cardinal.{0}) (size : #I ≤ Order.succ κ) :
    ∃ L : I → Set I, (∀ i, #(L i) ≤ κ) ∧ ∀ i j, i ≠ j → j ∈ L i ∨ i ∈ L j := by
  classical
  let U := (Order.succ κ).ord.ToType
  have card : #U = Order.succ κ := by simp [U]
  obtain ⟨e⟩ := (Cardinal.le_def I U).mp (size.trans card.ge)
  let L (i : I) : Set I := {j | e j < e i}
  refine ⟨L,?_,?_⟩
  · intro i
    let f : L i ↪ Set.Iio (e i) := ⟨fun j => ⟨e j.val,j.property⟩, fun x y eq =>
      Subtype.ext (e.injective (congrArg (fun q : Set.Iio (e i) => q.val) eq))⟩
    have bound : #(Set.Iio (e i)) < Order.succ κ :=
      (Cardinal.mk_Iio_lt (e i) (by change (#U).ord = typeLT U; simp [U])).trans_eq card
    exact (Cardinal.mk_le_of_injective f.injective).trans (Order.lt_succ_iff.mp bound)
  · intro i j ne
    exact lt_or_gt_of_ne (fun eq : e j = e i => ne (e.injective eq).symm)

/-- Each exact width class below κ contributes at most κ rows, and the
distinct relevant smaller cardinals can be indexed by the initial ordinal of κ. -/
theorem smaller_width_rows_bound {I : Type} (w : I → Cardinal.{0})
    (bound : ∀ μ, #({i | w i = μ} : Set I) ≤ Order.succ μ)
    (κ : Cardinal.{0}) (infinite : ℵ₀ ≤ κ) : #({i | w i < κ} : Set I) ≤ κ := by
  classical
  let U := κ.ord.ToType
  let r (x y : U) := x < y
  let m (x : U) := (Ordinal.typein r x).card
  have whole : Ordinal.type r = κ.ord := Ordinal.type_toType κ.ord
  have below (x : U) : m x < κ :=
    Cardinal.lt_ord.mp ((Ordinal.typein_lt_type r x).trans_eq whole)
  have cover : {i | w i < κ} ⊆ ⋃ x : U, {i : I | w i = m x} := by
    intro i hi
    obtain ⟨x,hx⟩ := Ordinal.typein_surj r ((Cardinal.ord_lt_ord.mpr hi).trans_eq whole.symm)
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change w i = (Ordinal.typein r x).card
    rw [hx, Cardinal.card_ord]
  exact (Cardinal.mk_le_mk_of_subset cover).trans (mk_iUnion_le_infinite_cardinal infinite
    (by simp [U]) _ (fun x => (bound (m x)).trans (Order.succ_le_of_lt (below x))))

/-- Individual outgoing budgets cover all pairs precisely when the number
of vertices of each fixed infinite budget μ is at most μ⁺. -/
theorem variable_pair_lists_iff {I : Type} (w : I → Cardinal.{0}) (infinite : ∀ i, ℵ₀ ≤ w i) :
    (∃ L : I → Set I, (∀ i, #(L i) ≤ w i) ∧ ∀ i j, i ≠ j → j ∈ L i ∨ i ∈ L j) ↔
    ∀ μ, #({i | w i = μ} : Set I) ≤ Order.succ μ := by
  classical
  let A (μ : Cardinal.{0}) : Set I := {i | w i = μ}
  constructor
  · rintro ⟨L,small,cover⟩ μ
    change #(A μ) ≤ Order.succ μ
    by_cases used : (A μ).Nonempty
    · obtain ⟨a,ha⟩ := used
      have inf : ℵ₀ ≤ μ := (infinite a).trans_eq ha
      let T (i : A μ) : Set (A μ) := Subtype.val ⁻¹' L i.val
      apply small_pair_lists_cardinal_bound inf T
      · intro i
        let f : T i ↪ L i.val := ⟨fun z => ⟨z.val.val,z.property⟩, fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : L i.val => z.val) h))⟩
        exact (Cardinal.mk_le_of_injective f.injective).trans ((small i.val).trans_eq i.property)
      · intro i j ne
        exact cover i j (fun eq => ne (Subtype.ext eq))
    · rw [Set.not_nonempty_iff_eq_empty.mp used]
      simp
  · intro bound
    choose Q smallQ coverQ using fun μ => pair_lists_of_successor_bound μ (bound μ)
    let same (i : I) : Set I := Subtype.val '' Q (w i) ⟨i,rfl⟩
    let lower (i : I) : Set I := {j | w j < w i}
    have share {μ : Cardinal.{0}} {i j : I} (hi : w i = μ) (hj : w j = μ)
        (h : (⟨j,hj⟩ : A μ) ∈ Q μ ⟨i,hi⟩) : j ∈ same i := by
      subst μ
      exact ⟨⟨j,hj⟩,h,rfl⟩
    refine ⟨fun i => lower i ∪ same i,?_,?_⟩
    · intro i
      have hs : #(same i) ≤ w i := Cardinal.mk_image_le.trans (smallQ _ _)
      exact (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le (infinite i)
        (smaller_width_rows_bound w bound (w i) (infinite i)) hs)
    · intro i j ne
      rcases lt_trichotomy (w j) (w i) with lt | eq | gt
      · exact Or.inl (Or.inl lt)
      · let a : A (w i) := ⟨i,rfl⟩
        let b : A (w i) := ⟨j,eq⟩
        have sides := coverQ (w i) a b (fun h => ne (congrArg Subtype.val h))
        exact sides.elim (fun h => Or.inl (Or.inr (share rfl eq h)))
          (fun h => Or.inr (Or.inr (share eq rfl h)))
      · exact Or.inr (Or.inl gt)

/-- All graphs can be realized as crossings of rayless rows of prescribed
infinite sizes iff every width class has size at most its cardinal successor. -/
theorem all_dependent_row_graphs_iff {I : Type} {V : I → Type} (infinite : ∀ i, ℵ₀ ≤ #(V i)) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H) ↔
    ∀ μ, #({i : I | #(V i) = μ} : Set I) ≤ Order.succ μ := by
  constructor
  · intro all
    obtain ⟨L,small,cover⟩ := (dependent_row_graph_iff infinite ⊤).mp (all ⊤)
    exact (variable_pair_lists_iff (fun i => #(V i)) infinite).mp ⟨L,small,cover⟩
  · intro bound H
    obtain ⟨L,small,cover⟩ := (variable_pair_lists_iff (fun i => #(V i)) infinite).mpr bound
    exact (dependent_row_graph_iff infinite H).mpr ⟨L,small,fun i j adj => cover i j adj.ne⟩

end OrdinalRay

#print axioms OrdinalRay.pair_lists_of_successor_bound
#print axioms OrdinalRay.smaller_width_rows_bound
#print axioms OrdinalRay.variable_pair_lists_iff
#print axioms OrdinalRay.all_dependent_row_graphs_iff

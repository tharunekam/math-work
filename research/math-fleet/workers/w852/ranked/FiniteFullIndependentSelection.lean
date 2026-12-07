import RaylessBlockRectangles
import FiniteSimultaneousRectangles
import IndependentOrderCopyOnEmbedding
import InitialOrdinal

/-! Simultaneous full-size independent selections in finitely many disjoint infinite sets. -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Pull back a rayless graph to the disjoint union of two disjoint sets, then
map a full empty rectangle in the pullback back into the original vertex set. -/
theorem full_rectangle_in_disjoint_sets {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A B : Set V) (separate : Disjoint A B) (a : ℵ₀ ≤ #A) (b : ℵ₀ ≤ #B) :
    ∃ S T : Set V, #A ≤ #S ∧ #B ≤ #T ∧ S ⊆ A ∧ T ⊆ B ∧
      SeparatedColumns G.Adj S T := by
  classical
  let put : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective put := by
    intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext eq)
      | inr y =>
        have same : (x : V) = (y : V) := eq
        exact False.elim (Set.disjoint_left.mp separate x.property (same.symm ▸ y.property))
    | inr x =>
      cases y with
      | inl y =>
        have same : (x : V) = (y : V) := eq
        exact False.elim (Set.disjoint_left.mp separate y.property (same ▸ x.property))
      | inr y => exact congrArg Sum.inr (Subtype.ext eq)
  have nr' : ¬ HasRay (G.comap put) := by
    rintro ⟨f, fi, fe⟩
    exact nr ⟨fun n => put (f n), inj.comp fi, fe⟩
  obtain ⟨S, T, s, t, apart⟩ := rayless_rectangle_between_infinite_sets (G.comap put) nr' a b
  refine ⟨Subtype.val '' S, Subtype.val '' T, s.trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm,
    t.trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact apart x hx y hy

/-- In a rayless graph every infinite subset has an independent subset of the
same cardinality, by the initial-ordinal partition theorem. -/
theorem full_independent_subset {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A : Set V) (inf : ℵ₀ ≤ #A) :
    ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B := by
  classical
  let κ := #A
  have card : #(κ.ord.ToType) = #A := by simp [κ]
  let e : κ.ord.ToType ≃ A := (Cardinal.eq.mp card).some
  let put : κ.ord.ToType ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  obtain ⟨f, apart⟩ := independent_order_copy_on_injection κ.ord (at_initial_ordinal κ inf) G nr put
  let sel (x : κ.ord.ToType) : V := put (f x)
  have inj : Function.Injective sel := put.injective.comp f.injective
  have size : #(Set.range sel) = #A := calc
    #(Set.range sel) = #κ.ord.ToType := Cardinal.mk_range_eq _ inj
    _ = #A := card
  refine ⟨Set.range sel, size.ge, ?_, (isIndepSet_iff G).2 ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (e (f x)).property
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
    exact apart x y (fun eq => ne (congrArg sel eq))

/-- A finite family of disjoint infinite sets in a rayless graph has a single
independent set meeting each original set in its full cardinality. The sets
may have different sizes, including singular cardinals of countable cofinality. -/
theorem full_independent_selection_in_finite_family {I V : Type} [Fintype I]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (D : I → Set V)
    (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (inf : ∀ i, ℵ₀ ≤ #(D i)) :
    ∃ P : Set V, G.IsIndepSet P ∧ ∀ i, #(D i) ≤ #(P ∩ D i : Set V) := by
  classical
  let large (i : I) (S : V → Prop) := (S : Set V) ⊆ D i ∧ #(D i) ≤ #((S : Set V))
  let ps : Finset (I × I) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have mem (i j : I) : (i,j) ∈ ps.toList ↔ i ≠ j := by simp [ps]
  have pair : ∀ i j, i ≠ j → ∀ A B, large i A → large j B →
      ∃ A' B', large i A' ∧ large j B' ∧
        (∀ x, A' x → A x) ∧ (∀ y, B' y → B y) ∧ SeparatedColumns G.Adj A' B' := by
    intro i j ne A B ha hb
    have d : Disjoint (A : Set V) (B : Set V) := (dis i j ne).mono ha.1 hb.1
    obtain ⟨S,T,s,t,sa,tb,apart⟩ := full_rectangle_in_disjoint_sets G nr A B d
      ((inf i).trans ha.2) ((inf j).trans hb.2)
    exact ⟨S,T,⟨sa.trans ha.1,ha.2.trans s⟩,⟨tb.trans hb.1,hb.2.trans t⟩,
      fun _ h => sa h, fun _ h => tb h,apart⟩
  obtain ⟨E, big, _, cross⟩ := finite_simultaneous_rectangles large G.Adj pair ps.toList
    (fun p h => (mem p.1 p.2).mp h) D (fun _ => ⟨Set.Subset.rfl, le_rfl⟩)
  have inside (i : I) := full_independent_subset G nr (E i) ((inf i).trans (big i).2)
  choose S size sub indep using inside
  refine ⟨⋃ i, S i, (isIndepSet_iff G).2 ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨i,xi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,yj⟩ := Set.mem_iUnion.mp hy
    by_cases ij : i = j
    · subst j
      exact (isIndepSet_iff G).mp (indep i) xi yj ne
    · exact cross (i,j) ((mem i j).mpr ij) x (sub i xi) y (sub j yj)
  · intro i
    apply ((big i).2.trans (size i)).trans
    apply Cardinal.mk_le_mk_of_subset
    exact fun x hx => ⟨Set.mem_iUnion.mpr ⟨i,hx⟩, (big i).1 (sub i hx)⟩

end OrdinalRay

#print axioms OrdinalRay.full_rectangle_in_disjoint_sets
#print axioms OrdinalRay.full_independent_subset
#print axioms OrdinalRay.full_independent_selection_in_finite_family

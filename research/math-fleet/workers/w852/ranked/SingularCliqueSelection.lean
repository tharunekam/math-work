import SingularIndependentPiece

/-! The singular-cardinal case of the Erdős–Dushnik–Miller theorem.
At stage i a whole independent set is chosen, with a small total neighborhood.
Only fewer than the cofinality many earlier neighborhoods must be excluded. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

theorem singular_independent_set {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : c.IsSingular) (size : c ≤ #V)
    (noClique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ S : Set V, c ≤ #S ∧ G.IsIndepSet S := by
  classical
  obtain ⟨A, large, thin⟩ := sparse_large_set G c size noClique
  obtain ⟨d, small, cofinal⟩ := cofinal_cardinal_layers c
  let I := c.ord.cof.ord.ToType
  let N (x : V) := A ∩ G.neighborSet x
  let forbidden (X : Set V) : Set V := ⋃ x : X, N x.val
  let Part := {X : Set V // X ⊆ A ∧ G.IsIndepSet X ∧ #(forbidden X) < c}
  have next (i : I) (prev : ∀ j : I, j < i → Part) :
      ∃ X : Part, d i ≤ #X.val ∧
        ∀ j h, ∀ x ∈ X.val, x ∉ forbidden (prev j h).val := by
    let J := {j : I // j < i}
    let U : Set V := ⋃ j : J, forbidden (prev j.val j.property).val
    have width : #J < c.ord.cof := by
      have h := Cardinal.mk_Iio_lt i
        (by change (#c.ord.cof.ord.ToType).ord = typeLT c.ord.cof.ord.ToType; simp)
      simpa only [J, I, Cardinal.mk_toType, Cardinal.card_ord] using h
    have removed : #U < c := union_below_cofinality c hc.aleph0_le width
      (fun j : J => forbidden (prev j.val j.property).val) (fun j => (prev j.val j.property).property.2.2)
    obtain ⟨X, sub, cardX, indep, cost⟩ :=
      singular_independent_piece G c hc A large noClique N thin U removed (d i) (small i)
    refine ⟨⟨X, fun x hx => (sub hx).1, indep, cost⟩, cardX, ?_⟩
    intro j h x hx hits
    exact (sub hx).2 (Set.mem_iUnion.mpr ⟨⟨j,h⟩, hits⟩)
  let pick (i : I) (prev : ∀ j : I, j < i → Part) := (next i prev).choose
  let seq : I → Part := wellFounded_lt.fix pick
  have eqn (i : I) : seq i = pick i (fun j _ => seq j) := WellFounded.fix_eq _ _ _
  have spec (i : I) : d i ≤ #(seq i).val ∧
      ∀ j : I, j < i → ∀ x ∈ (seq i).val, x ∉ forbidden (seq j).val := by
    let P (X : Part) := d i ≤ #X.val ∧ ∀ j : I, j < i → ∀ x ∈ X.val, x ∉ forbidden (seq j).val
    change P (seq i)
    exact (congrArg P (eqn i)).mpr (next i (fun j _ => seq j)).choose_spec
  let S : Set V := ⋃ i : I, (seq i).val
  have cross (i j : I) (ij : i < j) {x y : V} (hx : x ∈ (seq i).val)
      (hy : y ∈ (seq j).val) : ¬ G.Adj x y := by
    intro edge
    apply (spec j).2 i ij y hy
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩, (seq j).property.1 hy, edge⟩
  refine ⟨S, ?_, (isIndepSet_iff G).2 ?_⟩
  · by_contra! tooSmall
    obtain ⟨i, hi⟩ := cofinal (Order.succ (#S)) (hc.isSuccLimit.succ_lt tooSmall)
    exact (Order.lt_succ (#S)).not_ge (hi.trans ((spec i).1.trans
      (Cardinal.mk_le_mk_of_subset (Set.subset_iUnion (fun j : I => (seq j).val) i))))
  · intro x hx y hy ne
    obtain ⟨i, ix⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, jy⟩ := Set.mem_iUnion.mp hy
    rcases lt_trichotomy i j with before | same | after
    · exact cross i j before ix jy
    · subst j
      exact ((isIndepSet_iff G).1 (seq i).property.2.1) ix jy ne
    · exact fun edge => cross j i after jy ix edge.symm

/-- Every infinite cardinal has the graph partition relation κ → (κ, ω)². -/
theorem cardinal_independent_or_clique {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (size : c ≤ #V)
    (noClique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ f : c.ord.ToType → V, Function.Injective f ∧ ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  rcases Cardinal.isRegular_or_isSingular hc with regular | singular
  · exact regular_independent_or_clique G c regular size noClique
  · obtain ⟨S, large, indep⟩ := singular_independent_set G c singular size noClique
    obtain ⟨e⟩ := (Cardinal.le_def c.ord.ToType S).mp (by simpa using large)
    refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
    intro i j ij
    apply ((isIndepSet_iff G).1 indep) (e i).property (e j).property
    intro eq
    exact ij.ne (e.injective (Subtype.ext eq))

end OrdinalRay

#print axioms OrdinalRay.singular_independent_set
#print axioms OrdinalRay.cardinal_independent_or_clique

import PrincipalChromaticObstructions

/-! # Disjoint finite chromatic obstructions in induced suborders -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph Set
open scoped Cardinal

/-- A finite obstruction found in an induced suborder gives a finite
set of ambient vertices contained in that suborder. -/
theorem finite_obstruction_contained_in_principal_copy {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (η : Ordinal.{0}) (absent : ω ^ η ∉ independentSpectrum G)
    (S : Set V) (full : typeLT S = ω ^ η) (n : ℕ) :
    ∃ F : Finset V, (F : Set V) ⊆ S ∧ ¬ (G.induce (F : Set V)).Colorable n := by
  classical
  obtain ⟨L, bad⟩ := finite_obstruction_in_every_principal_suborder G η absent S full n
  let F := L.image Subtype.val
  have within (x : L) : x.val.val ∈ F := Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩
  refine ⟨F,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  · rintro ⟨color⟩
    apply bad
    exact ⟨SimpleGraph.Coloring.mk (fun x => color ⟨x.val.val,within x⟩) (fun edge => color.valid edge)⟩

/-- Removing an arbitrary smaller order type from a principal carrier
still leaves a finite obstruction to each prescribed palette. -/
theorem finite_obstruction_avoiding_short_order {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (absent : ω ^ η ∉ independentSpectrum G) (D : Set V) (small : typeLT D < ω ^ η) (n : ℕ) :
    ∃ F : Finset V, Disjoint (F : Set V) D ∧ ¬ (G.induce (F : Set V)).Colorable n := by
  have whole : typeLT (Set.univ : Set V) = ω ^ η := OMA.Erdos601EHM.typeLT_univ.trans size
  obtain ⟨F, sub, bad⟩ := finite_obstruction_contained_in_principal_copy G η absent
    (Set.univ \ D) (OMA.Erdos601EHM.typeLT_sdiff_of_lt_omega0_opow whole small) n
  exact ⟨F,Set.disjoint_left.mpr (fun _ h => (sub h).2),bad⟩

/-- A union of fewer than an infinite cardinal many finite sets has
cardinality strictly below that cardinal, also when it is singular. -/
theorem finite_sets_union_below {I V : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (few : #I < κ) (f : I → Finset V) : #(⋃ i, (f i : Set V)) < κ := by
  rcases infinite.eq_or_lt with rfl | uncountable
  · exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular Cardinal.isRegular_aleph0 few).mpr
      (fun i => Cardinal.finset_card_lt_aleph0 (f i))
  · exact (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt uncountable.le few
      ((ciSup_le' (fun i => (Cardinal.finset_card_lt_aleph0 (f i)).le)).trans_lt uncountable))

/-- On a principal carrier of infinite cardinality κ, missing its full
independent type forces κ pairwise disjoint finite chromatic obstructions.
Each index can specify its own finite palette. -/
theorem disjoint_finite_chromatic_obstructions {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (absent : ω ^ η ∉ independentSpectrum G) {κ : Cardinal.{0}} (card : (ω ^ η).card = κ)
    (infinite : ℵ₀ ≤ κ) (palette : κ.ord.ToType → ℕ) :
    ∃ F : κ.ord.ToType → Finset V, (∀ i, ¬ (G.induce (F i : Set V)).Colorable (palette i)) ∧
      ∀ i j, i < j → Disjoint (F i : Set V) (F j : Set V) := by
  classical
  let I := κ.ord.ToType
  have mkI : #I = κ := by simp [I]
  have tiny (i : I) : #(Set.Iio i) < κ := (Cardinal.mk_Iio_lt i (by simp [I])).trans_eq mkI
  have available (i : I) (prev : ∀ j, j < i → Finset V) : ∃ A : Finset V,
      (¬ (G.induce (A : Set V)).Colorable (palette i)) ∧ ∀ j (h : j < i), Disjoint (prev j h : Set V) (A : Set V) := by
    let D := ⋃ j : Set.Iio i, (prev j.val j.property : Set V)
    have small : #D < κ := finite_sets_union_below infinite (tiny i) _
    have ordSmall : typeLT D < ω ^ η := by
      apply lt_of_not_ge
      intro le
      apply small.not_ge
      simpa only [Ordinal.card_type, card] using Ordinal.card_le_card le
    obtain ⟨A, away, fail⟩ := finite_obstruction_avoiding_short_order G η size absent D ordSmall (palette i)
    refine ⟨A, fail, fun j h => Set.disjoint_left.mpr ?_⟩
    intro x hx ha
    exact Set.disjoint_left.mp away ha (Set.mem_iUnion.mpr ⟨⟨j,h⟩,hx⟩)
  let select (i : I) (prev : ∀ j, j < i → Finset V) := (available i prev).choose
  let F : I → Finset V := wellFounded_lt.fix select
  have chosen (i : I) : (¬ (G.induce (F i : Set V)).Colorable (palette i)) ∧
      ∀ j, j < i → Disjoint (F j : Set V) (F i : Set V) := by
    let P (A : Finset V) := (¬ (G.induce (A : Set V)).Colorable (palette i)) ∧
      ∀ j, j < i → Disjoint (F j : Set V) (A : Set V)
    change P (F i)
    have eq : F i = select i (fun j _ => F j) := WellFounded.fix_eq _ _ _
    exact (congrArg P eq).mpr (available i (fun j _ => F j)).choose_spec
  exact ⟨F,fun i => (chosen i).1,fun i j h => (chosen j).2 i h⟩

end OrdinalRay

#print axioms OrdinalRay.finite_obstruction_contained_in_principal_copy
#print axioms OrdinalRay.finite_obstruction_avoiding_short_order
#print axioms OrdinalRay.finite_sets_union_below
#print axioms OrdinalRay.disjoint_finite_chromatic_obstructions

import HereditaryPruningSpectrum

/-! A missing principal order type persists inside every ordered copy at each finite pruning stage. -/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

/-- Increasing embeddings that preserve edges induce increasing embeddings on all pruning layers. -/
theorem ordertype_map_layer {U V : Type} [LinearOrder U] [WellFoundedLT U]
    [LinearOrder V] [WellFoundedLT V] (κ : Cardinal) (M : U → Set U) (N : V → Set V)
    (e : (fun x y : U => x < y) ↪r (fun x y : V => x < y))
    (edges : ∀ x y, y ∈ M x → e y ∈ N (e x)) (a : Ordinal) :
    typeLT (layer κ M Set.univ a) ≤ typeLT (layer κ N Set.univ a) := by
  let up : ↥(layer κ M Set.univ a) → ↥(layer κ N Set.univ a) :=
    fun p => ⟨e p.val, map_layer κ M N e e.injective edges a p.val p.property⟩
  apply Ordinal.type_le_iff'.mpr
  refine ⟨{ toFun := up, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro x y eq
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val eq
  · intro x y
    change e x.val < e y.val ↔ x.val < y.val
    exact e.map_rel_iff

end DegreePruning

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- If an ambient independent type is missing, every ordered copy of that type
keeps its full order type through every finite pruning stage, even in the
induced graph on that copy. -/
theorem missing_principal_persists_on_every_copy {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (absent : ω ^ η ∉ independentSpectrum G)
    (e : (fun x y : (ω ^ η).ToType => x < y) ↪r (fun x y : V => x < y))
    (n : ℕ) : typeLT (DegreePruning.layer κ (G.comap e).neighborSet Set.univ (n : Ordinal)) =
      ω ^ η := by
  let H := G.comap e
  have hr : ¬ HasRay H := rayless_comap G rayless e e.injective
  have inc : StrictMono (fun x => e x) := fun _ _ h => e.map_rel_iff.mpr h
  have bad : ω ^ η ∉ independentSpectrum H := fun copy =>
    absent (spectrum_comap_subset G e inc copy)
  obtain ⟨b, _, lim, _, earlier⟩ := first_principal_degree_loss_is_limit H hr η
    (Ordinal.type_toType (ω ^ η)) bad reg eligible
  exact earlier (n : Ordinal) (Ordinal.natCast_lt_of_isSuccLimit lim n)

/-- Even a nonempty residual layer suffices: its order type may have the full
cardinality of the original target, provided its order type is smaller. -/
theorem principal_copy_of_short_finite_layer {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (size : ω ^ η ≤ typeLT V) (n : ℕ)
    (short : typeLT (DegreePruning.layer κ G.neighborSet Set.univ (n : Ordinal)) < ω ^ η) :
    ω ^ η ∈ independentSpectrum G := by
  have existsCopy :
      Nonempty ((fun x y : (ω ^ η).ToType => x < y) ↪r (fun x y : V => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using size
  obtain ⟨e⟩ := existsCopy
  by_contra absent
  have eq := missing_principal_persists_on_every_copy G rayless η reg eligible absent e n
  have lift := DegreePruning.ordertype_map_layer κ (G.comap e).neighborSet G.neighborSet e
    (fun _ _ h => h) (n : Ordinal)
  rw [eq] at lift
  exact short.not_ge lift

/-- At the Erdős–Hajnal–Milner boundary one may repeatedly remove all
vertices of countable degree. A single finite residual of smaller order type
is enough, even when the residual is uncountable. -/
theorem ehm_boundary_copy_of_short_uncountable_degree_layer
    {V : Type} [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (size : (ω_ 1) ^ (ω + 2) ≤ typeLT V) (n : ℕ)
    (short : typeLT (DegreePruning.layer ℵ₁ G.neighborSet Set.univ (n : Ordinal)) <
      (ω_ 1) ^ (ω + 2)) : (ω_ 1) ^ (ω + 2) ∈ independentSpectrum G := by
  let β : Ordinal := (ω_ 1) ^ (ω + 2)
  have base : Ordinal.IsPrincipal (· + ·) (ω_ 1 : Ordinal.{0}) := by
    simpa using Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph (1 : Ordinal.{0}))
  have closed : Ordinal.IsPrincipal (· + ·) β := Ordinal.isPrincipal_add_opow_of_isPrincipal_add base _
  have pos : 0 < β := Ordinal.opow_pos _ (Ordinal.omega_pos 1)
  have live : (ω_ 1 : Ordinal) ≤ β := by
    simpa [β] using Ordinal.opow_le_opow_right (Ordinal.omega_pos 1)
      (show (1 : Ordinal) ≤ ω + 2 from Ordinal.one_lt_omega0.le.trans le_self_add)
  have large : ℵ₁ ≤ β.card := by simpa only [Ordinal.card_omega] using Ordinal.card_le_card live
  obtain z | ⟨η, eq⟩ := Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp closed
  · exact (pos.ne' z).elim
  · have eligible : ℵ₁ ≤ (ω ^ η).card := by rwa [eq]
    change β ∈ independentSpectrum G
    rw [← eq]
    exact principal_copy_of_short_finite_layer G rayless η Cardinal.isRegular_aleph_one eligible
      (eq.le.trans size) n (short.trans_eq eq.symm)

end OrdinalRay

#print axioms DegreePruning.ordertype_map_layer
#print axioms OrdinalRay.missing_principal_persists_on_every_copy
#print axioms OrdinalRay.principal_copy_of_short_finite_layer
#print axioms OrdinalRay.ehm_boundary_copy_of_short_uncountable_degree_layer

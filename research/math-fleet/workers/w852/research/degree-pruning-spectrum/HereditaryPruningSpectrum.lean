import PrincipalSeparatorObstruction

/-! Inheritance of finite degree-pruning depth and the Erdős–Hajnal–Milner boundary. -/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

/-- Injective edge-preserving maps preserve membership in every pruning layer.
The range can be a noninduced subgraph of the ambient graph. -/
theorem map_layer {U V : Type} (κ : Cardinal) (M : U → Set U) (N : V → Set V)
    (f : U → V) (inj : Function.Injective f)
    (edges : ∀ x y, y ∈ M x → f y ∈ N (f x)) (a : Ordinal) :
    ∀ x, x ∈ layer κ M Set.univ a → f x ∈ layer κ N Set.univ a := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro x _
    rw [zero_layer]
    exact Set.mem_univ _
  | add_one a ih =>
    intro x hx
    rw [successor_layer] at hx ⊢
    let liftPoint : ↥(M x ∩ layer κ M Set.univ a) → ↥(N (f x) ∩ layer κ N Set.univ a) :=
      fun y => ⟨f y.val,edges x y.val y.property.1,ih y.val y.property.2⟩
    have faithful : Function.Injective liftPoint := by
      intro y z eq
      apply Subtype.ext
      apply inj
      exact congrArg Subtype.val eq
    exact ⟨ih x hx.1,hx.2.trans (Cardinal.mk_le_of_injective faithful)⟩
  | limit a lim ih =>
    intro x hx
    rw [limit_layer κ _ _ lim,Set.mem_iInter] at hx ⊢
    exact fun b => ih b.val b.property x (hx b)

end DegreePruning

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- When a regular-threshold pruning process ends at a finite stage, every
eligible principal order type below the carrier has an independent copy,
regardless of the Schmidt rank of the graph. -/
theorem principal_suborders_of_finite_pruning {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (size : ω ^ η ≤ typeLT V) (n : ℕ)
    (empty : DegreePruning.layer κ G.neighborSet Set.univ (n : Ordinal) = ∅) :
    ω ^ η ∈ independentSpectrum G := by
  let α : Ordinal := ω ^ η
  have emb : Nonempty ((fun x y : α.ToType => x < y) ↪r (fun x y : V => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using size
  obtain ⟨e⟩ := emb
  let f : α.ToType → V := e
  have inc : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  let H := G.comap f
  have hr : ¬ HasRay H := rayless_comap G rayless f e.injective
  have sizeH : typeLT α.ToType = ω ^ η := Ordinal.type_toType α
  by_contra absent
  have bad : ω ^ η ∉ independentSpectrum H := fun copy =>
    absent (spectrum_comap_subset G f inc copy)
  obtain ⟨b,_,lim,_,earlier⟩ := first_principal_degree_loss_is_limit H hr η sizeH bad reg eligible
  have eq := earlier (n : Ordinal) (Ordinal.natCast_lt_of_isSuccLimit lim n)
  have short : DegreePruning.layer κ H.neighborSet Set.univ (n : Ordinal) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have front := DegreePruning.map_layer κ H.neighborSet G.neighborSet f e.injective
      (fun _ _ h => h) (n : Ordinal) x hx
    rw [empty] at front
    exact front
  change typeLT (DegreePruning.layer κ H.neighborSet Set.univ (n : Ordinal)) = ω ^ η at eq
  rw [short] at eq
  exact (ne_of_lt (Ordinal.opow_pos η Ordinal.omega0_pos)) (by simpa using eq)

/-- A finite pruning depth gives the full boundary copy, even when the
carrier is larger than the boundary and the Schmidt rank is unbounded. -/
theorem ehm_boundary_copy_of_finite_pruning {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (size : (ω_ 1) ^ (ω + 2) ≤ typeLT V)
    (n : ℕ) (empty : DegreePruning.layer ℵ₀ G.neighborSet Set.univ (n : Ordinal) = ∅) :
    (ω_ 1) ^ (ω + 2) ∈ independentSpectrum G := by
  have base : Ordinal.IsPrincipal (· + ·) (ω_ 1 : Ordinal.{0}) := by
    simpa using Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph (1 : Ordinal.{0}))
  let boundary : Ordinal := (ω_ 1) ^ (ω + 2)
  have closed : Ordinal.IsPrincipal (· + ·) boundary := Ordinal.isPrincipal_add_opow_of_isPrincipal_add base _
  have pos : 0 < boundary := Ordinal.opow_pos _ (Ordinal.omega_pos 1)
  have large : ω ≤ boundary := Ordinal.omega0_lt_omega_one.le.trans (by
    simpa using Ordinal.opow_le_opow_right (Ordinal.omega_pos 1)
      (show (1 : Ordinal) ≤ ω + 2 from Ordinal.one_lt_omega0.le.trans le_self_add))
  obtain z | ⟨η,eq⟩ := Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp closed
  · exact (pos.ne' z).elim
  · have card : ℵ₀ ≤ (ω ^ η).card := Ordinal.aleph0_le_card.mpr (large.trans_eq eq.symm)
    have fits : ω ^ η ≤ typeLT V := eq.le.trans size
    change boundary ∈ independentSpectrum G
    rw [← eq]
    exact principal_suborders_of_finite_pruning G rayless η Cardinal.isRegular_aleph0 card fits n empty

end OrdinalRay

#print axioms DegreePruning.map_layer
#print axioms OrdinalRay.principal_suborders_of_finite_pruning
#print axioms OrdinalRay.ehm_boundary_copy_of_finite_pruning

import FullSizeReservoirHitting
import SharpReservoirThreshold

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- A finite family of arbitrary infinite vertex sets can be met infinitely often by
one independent set, unconditionally, even when the sets have arbitrary overlap. -/
theorem independently_hit_finitely_many_infinite_sets {V I : Type} [Finite I]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (big : ∀ i, (A i).Infinite) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Infinite := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨∅,by simp,fun i => isEmptyElim i⟩
  | inr inhabited =>
    let K := (ℵ₀ : Cardinal.{0}).ord.ToType
    have size : #K = ℵ₀ := by simp [K]
    let _ : Countable K := Cardinal.mk_le_aleph0_iff.mp size.le
    let _ : Nonempty K := Cardinal.mk_ne_zero_iff.mp (size.trans_ne Cardinal.aleph0_ne_zero)
    obtain ⟨S,ind,hit⟩ := independently_hit_large_reservoirs_in_full_size Cardinal.isRegular_aleph0
      (Cardinal.lt_aleph0_iff_finite.mpr inferInstance) (martinAxiomFor_countable (I × K))
      G rayless A (fun i => not_lt.mp (fun h => big i (Cardinal.lt_aleph0_iff_subtype_finite.mp h)))
    exact ⟨S,ind,fun i fin => (not_lt_of_ge (hit i)) fin.lt_aleph0⟩

/-- Finiteness of the family is exactly the condition that guarantees independent
infinite intersections in every rayless graph when the reservoirs are only infinite. -/
theorem infinite_reservoir_hitting_iff_finite (I : Type) :
    (∀ (V : Type) (G : SimpleGraph V), ¬ HasRay G → ∀ A : I → Set V,
      (∀ i, (A i).Infinite) → ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Infinite) ↔
    Finite I := by
  classical
  constructor
  · intro all
    by_contra h
    let _ : Infinite I := not_finite_iff_infinite.mp h
    let e := Infinite.natEmbedding I
    let f : I → ℕ := Function.invFun e
    have left : Function.LeftInverse f e := Function.leftInverse_invFun e.injective
    obtain ⟨S,ind,hit⟩ := all _ reservoirStarGraph reservoirStarGraph_rayless
      (fun i => starReservoirs (f i)) (fun i => starReservoirs_infinite (f i))
    apply starReservoirs_no_independent_hitting_set
    exact ⟨S,ind,fun n => by simpa only [left n] using (hit (e n)).nonempty⟩
  · intro fin _ G rayless A big
    exact independently_hit_finitely_many_infinite_sets G rayless A big

end OrdinalRay

#print axioms OrdinalRay.independently_hit_finitely_many_infinite_sets
#print axioms OrdinalRay.infinite_reservoir_hitting_iff_finite

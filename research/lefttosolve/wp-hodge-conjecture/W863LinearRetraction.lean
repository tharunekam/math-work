import W863LinearPlanes
import Mathlib.Algebra.Module.Projective

/-!
# A low-rank ambient projection preserving prescribed linear coordinates

Split the restriction of the coordinate map to `W` over its image. A linear
retraction onto that image lets the splitting act on every ambient vector.
The resulting projection takes values in `W` and preserves the prescribed
coordinates on `W`, including when the restricted map has rank zero.
-/

namespace W863LinearRetraction

open W863LinearPlanes

/-- Project onto a subspace of `W` of dimension at most `k + 1` while
preserving the values of the prescribed linear map on all of `W`. -/
theorem exists_projector {n k : ℕ} (W : Submodule ℂ (Coordinates n))
    (L : Coordinates n →ₗ[ℂ] (Fin (k + 1) → ℂ)) :
    ∃ p : Coordinates n →ₗ[ℂ] Coordinates n,
      (∀ z, p (p z) = p z) ∧ LinearMap.range p ≤ W ∧
      Module.finrank ℂ (LinearMap.range p) ≤ k + 1 ∧
      (∀ z ∈ W, p z = 0 ↔ L z = 0) ∧ (∀ z ∈ W, L (p z) = L z) := by
  let F := L.comp W.subtype
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have lift (y : F.range) : F (s y) = (y : Fin (k + 1) → ℂ) :=
    congrArg Subtype.val (DFunLike.congr_fun hs y)
  have retract (y : F.range) : F.range.subtype.leftInverse (y : Fin (k + 1) → ℂ) = y :=
    LinearMap.leftInverse_apply_of_inj F.range.ker_subtype y
  let project := F.range.subtype.leftInverse.comp L
  let embed := W.subtype.comp s
  let p := embed.comp project
  have roundtrip (y : F.range) : project (embed y) = y := by
    change F.range.subtype.leftInverse (F (s y)) = y
    rw [lift]
    exact retract y
  have idem (z : Coordinates n) : p (p z) = p z :=
    congrArg embed (roundtrip (project z))
  have range_le : p.range ≤ W := by
    rintro _ ⟨z, rfl⟩
    exact (s (project z)).property
  have agree (z : Coordinates n) (hz : z ∈ W) : L (p z) = L z := by
    let w : W := ⟨z, hz⟩
    have hp : project z = F.rangeRestrict w := retract (F.rangeRestrict w)
    exact (lift (project z)).trans (congrArg Subtype.val hp)
  have kernel_on (z : Coordinates n) (hz : z ∈ W) : p z = 0 ↔ L z = 0 := by
    constructor
    · intro h
      exact (agree z hz).symm.trans ((congrArg L h).trans L.map_zero)
    · intro h
      change embed (F.range.subtype.leftInverse (L z)) = 0
      rw [h, map_zero, map_zero]
  have fixes (a : p.range) : p (a : Coordinates n) = a := by
    obtain ⟨z, hz⟩ := a.property
    rw [← hz]
    exact idem z
  have inj : Function.Injective (L.comp p.range.subtype) := by
    intro a b h
    apply Subtype.ext
    have hp : p (a : Coordinates n) = p (b : Coordinates n) :=
      congrArg (fun y : Fin (k + 1) → ℂ => embed (F.range.subtype.leftInverse y)) h
    exact (fixes a).symm.trans (hp.trans (fixes b))
  refine ⟨p, idem, range_le, ?_, kernel_on, agree⟩
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

end W863LinearRetraction

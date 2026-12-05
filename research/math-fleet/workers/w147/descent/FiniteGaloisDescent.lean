import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.NumberField.Basic

/-! Finite Galois descent for an elliptic-curve cocycle with open fibres.
The finite normal subextension is supplied by Mathlib's Krull neighborhood theorem. -/

open WeierstrassCurve

namespace BSDResearch

variable {K : Type*} [Field K] [CharZero K] (E : Affine K)

/-- A continuous elliptic-curve cocycle vanishes on the open normal subgroup fixing a finite
Galois subextension. Its index is the degree of that subextension. -/
theorem exists_finiteGalois_zero_restriction
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (hopen : ∀ P, IsOpen {σ | c σ = P})
    (hcoc : ∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧ IsGalois K F ∧
      IsOpen (F.fixingSubgroup : Set (Field.absoluteGaloisGroup K)) ∧ F.fixingSubgroup.Normal ∧
      F.fixingSubgroup.FiniteIndex ∧ F.fixingSubgroup.index = Module.finrank K F ∧
      ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c σ = 0 := by
  have hmap : Affine.Point.map (W' := E) (1 : Field.absoluteGaloisGroup K).toAlgHom (c 1) = 0 := by
    apply add_left_cancel (a := c 1)
    simpa only [one_mul, add_zero] using (hcoc 1 1).symm
  have h1 : c 1 = 0 := by
    apply Affine.Point.map_injective (W' := E) (f := (1 : Field.absoluteGaloisGroup K).toAlgHom)
    simpa only [map_zero] using hmap
  obtain ⟨F, hfin, hnormal, hzero⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) {σ | c σ = 0}).mp
      ((hopen 0).mem_nhds h1)
  letI := hfin
  letI := hnormal
  letI : IsGalois K F := ⟨⟩
  have hdegree : Module.finrank K F = F.fixingSubgroup.index :=
    IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := AlgebraicClosure K) (L := F)
  exact ⟨F, hfin, inferInstance, F.fixingSubgroup_isOpen, inferInstance,
    ⟨by rw [← hdegree]; exact Module.finrank_pos.ne'⟩, hdegree.symm, fun _ h => hzero h⟩

end BSDResearch

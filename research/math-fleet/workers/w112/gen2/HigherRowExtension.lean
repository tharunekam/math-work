import IntegralRowReconstruction
import OmittedChamberCriterion

/-! A physical basis of higher-boundary rows supplies the omitted-chamber prescriptions. -/
namespace W112.HigherRowExtension

open OMA.S_mo_364725 W112.DualShape W112.FinitePhysicalSelection
open W112.PhysicalIncidenceMatrix W112.PhysicalColumnRelations
open W112.DualPhysicalSurjectivity (fullDual)
open W112.OmittedChamberCriterion

theorem from_rows {R C H : Type*} [Fintype R] [Fintype C] [Fintype H]
    (A : Matrix R C ℤ) (D : Matrix C H ℤ) (k : R ↪ C)
    [Fintype {t : C // t ∉ Set.range k}]
    (E : Matrix C {t : C // t ∉ Set.range k} ℤ)
    (exactness : ∀ v : C → ℤ, A.mulVec v = 0 ↔ ∃ z, D.mulVec z = v)
    (section_on : ∀ f : {t : C // t ∉ Set.range k} → ℤ, ∀ i : {t : C // t ∉ Set.range k}, E.mulVec f i.val = f i)
    (reconstruct : ∀ z : H → ℤ, E.mulVec (fun i => D.mulVec z i.val) = D.mulVec z)
    (independent : ∀ f : {t : C // t ∉ Set.range k} → ℤ,
      ∃ d : ℤ, d ≠ 0 ∧ ∃ z : H → ℤ, ∀ i : {t : C // t ∉ Set.range k}, D.mulVec z i.val = d * f i) :
    PrescribesOmitted D k := by
  intro f
  obtain ⟨w,hw⟩ := W112.IntegralRowReconstruction.prescribe A D Subtype.val E
    exactness section_on reconstruct independent (fun i => f i.val)
  exact ⟨w,fun t ht => hw ⟨t,ht⟩⟩

theorem extension_of_row_reconstruction {m n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (hn : 0<n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X)
    (k : Ridge a p ↪ Chamber (fullDual X) p)
    [Fintype {t : Chamber (fullDual X) p // t ∉ Set.range k}]
    (E : Matrix (Chamber (fullDual X) p) {t // t ∉ Set.range k} ℤ)
    (section_on : ∀ f : {t // t ∉ Set.range k} → ℤ, ∀ i : {t : Chamber (fullDual X) p // t ∉ Set.range k}, E.mulVec f i.val = f i)
    (reconstruct : ∀ z, E.mulVec (fun i => (nextMatrix (fullDual X) p).mulVec z i.val) =
      (nextMatrix (fullDual X) p).mulVec z)
    (independent : ∀ f : {t // t ∉ Set.range k} → ℤ, ∃ d : ℤ, d ≠ 0 ∧ ∃ z,
      ∀ i : {t : Chamber (fullDual X) p // t ∉ Set.range k}, (nextMatrix (fullDual X) p).mulVec z i.val = d * f i) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  apply (extension_iff_omitted dim hn a cx dx vx ax).mpr
  exact ⟨k,from_rows (matrix a (fullDual X) p) (nextMatrix (fullDual X) p) k E
    (ambient_relations dim a cx dx vx ax) section_on reconstruct independent⟩

end W112.HigherRowExtension

import Cell17Flat
import FlatVega
import CanonicalRegions
import CanonicalForms

namespace W22Vega13.Cell17Affine
open scoped BigOperators
open AffineSelectors QuadraticCertificate

set_option maxRecDepth 100000 in
theorem agrees_base : ∀ (k : Fin 38) (i : Fin 13),
    forms (Fin.castAdd 5 k) i = CanonicalForms.literalForms k i := by decide +kernel

set_option maxRecDepth 100000 in
theorem agrees_region : ∀ (k : Fin 5) (i : Fin 13),
    forms (Fin.natAdd 38 k) i = OuterForms.region (OuterForms.bits 17 k) k i := by decide +kernel

theorem canonical (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InComplementCell (OuterForms.bits 17) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  apply sparse_half (FlatVega.weights w) (FlatVega.weights_mass w hw)
    (fun i => hw.nonneg (FlatVega.flatten.symm i))
  intro j
  by_cases hj : j.val < 38
  · let k : Fin 38 := ⟨j.val, hj⟩
    have he : j = Fin.castAdd 5 k := Fin.ext rfl
    rw [he, show forms (Fin.castAdd 5 k) = CanonicalForms.literalForms k
      from funext (agrees_base k)]
    exact (CanonicalForms.raw_holds w hw k).nonneg
  · let k : Fin 5 := ⟨j.val - 38, by omega⟩
    have he : j = Fin.natAdd 38 k := by
      apply Fin.ext
      change j.val = 38 + (j.val - 38)
      omega
    rw [he, show forms (Fin.natAdd 38 k) = OuterForms.region (OuterForms.bits 17 k) k
      from funext (agrees_region k)]
    exact OuterForms.region_value_nonneg w hw (OuterForms.bits 17) hc k

#print axioms canonical
end W22Vega13.Cell17Affine

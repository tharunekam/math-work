import TenDeletionGeometry
import PaletteEncoding

namespace Erdos132.TenDeletionSpectrum

open Erdos132.PlanarGram

/-- Every four-distance ten-site plane set would encode a realization of a
forbidden ten-site coloured pattern. The implication only needs the exact
classification of realizable nine-site colourings. -/
theorem five_distances (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card = 10) :
    5 ≤ (A.offDiag.image (fun e => dist e.1 e.2)).card := by
  by_contra! few
  have small : (A.offDiag.image (fun e => dist e.1 e.2)).card ≤ 4 := by omega
  obtain ⟨p, x, d, inject, edge, _⟩ := PaletteEncoding.exists_encoding A size (by decide : 0 < 4) small
  exact TenDeletionGeometry.no_realization classify d
    ⟨fun i => (p i).val, x, Subtype.val_injective.comp p.injective, inject, edge⟩

end Erdos132.TenDeletionSpectrum

#print axioms Erdos132.TenDeletionSpectrum.five_distances

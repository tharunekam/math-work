import PhysicalStack
import WCF16B2Data


namespace CapDP.Packed.WCF16B2.Seam
open CapDP.SymbolicImage CapDP.WeightedSeam CapDP.GeometryTransfer CapDP.PhysicalImage

theorem check : excluded child (seamLayout 16) (root 16 2) (root 15 2) 0 = true := by
  decide +kernel

theorem physical (w e : Boundary) (lo : Disjoint w.now e.next) (hi : Disjoint w.next e.now)
    (west : Reads child (root 16 2) (stateWord 16 w))
    (east : Reads child (root 15 2) (stateWord 16 e))
    (zero : vacancies 16 w e = 0) : False := by
  apply actual_excludes 16 w e lo hi child dead (root 16 2) (root 15 2) west east
  rw [zero]
  exact check

end CapDP.Packed.WCF16B2.Seam

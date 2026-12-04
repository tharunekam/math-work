import SparseMoves
import WCF16B2Data

namespace CapDP.Packed.WCF16B2.SC15
open CapDP.WeightedPhysical

theorem b0d0 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 15 0) (root 16 0) 0 0=true := by decide +kernel

theorem b0d1 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 15 0) (root 16 1) 0 1=true := by decide +kernel

theorem b0d2 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 15 0) (root 16 2) 0 2=true := by decide +kernel

theorem b1d0 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 15 1) (root 16 1) 0 0=true := by decide +kernel

theorem b1d1 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 15 1) (root 16 2) 0 1=true := by decide +kernel

theorem b2d0 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 15 2) (root 16 2) 0 0=true := by decide +kernel

end CapDP.Packed.WCF16B2.SC15

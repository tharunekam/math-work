import SparseMoves
import WCF16B2Data

namespace CapDP.Packed.WCF16B2.SC11
open CapDP.WeightedPhysical

theorem b0d0 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 11 0) (root 12 0) 0 0=true := by decide +kernel

theorem b0d1 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 11 0) (root 12 1) 0 1=true := by decide +kernel

theorem b0d2 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 11 0) (root 12 2) 0 2=true := by decide +kernel

theorem b1d0 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 11 1) (root 12 1) 0 0=true := by decide +kernel

theorem b1d1 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 11 1) (root 12 2) 0 1=true := by decide +kernel

theorem b2d0 : CapDP.SparseMoves.check child (freeLayout 16)
    (root 11 2) (root 12 2) 0 0=true := by decide +kernel

end CapDP.Packed.WCF16B2.SC11

import WCF16B2Data

namespace CapDP.Packed.WCF16B2.C11
open CapDP.SymbolicImage CapDP.WeightedImage CapDP.WeightedPhysical

theorem b0d0 : direct child (freeLayout 16)
    ⟨root 11 0,root 12 0,0⟩ 0=true := by decide +kernel

theorem b0d1 : direct child (freeLayout 16)
    ⟨root 11 0,root 12 1,0⟩ 1=true := by decide +kernel

theorem b0d2 : direct child (freeLayout 16)
    ⟨root 11 0,root 12 2,0⟩ 2=true := by decide +kernel

theorem b1d0 : direct child (freeLayout 16)
    ⟨root 11 1,root 12 1,0⟩ 0=true := by decide +kernel

theorem b1d1 : direct child (freeLayout 16)
    ⟨root 11 1,root 12 2,0⟩ 1=true := by decide +kernel

theorem b2d0 : direct child (freeLayout 16)
    ⟨root 11 2,root 12 2,0⟩ 0=true := by decide +kernel

end CapDP.Packed.WCF16B2.C11

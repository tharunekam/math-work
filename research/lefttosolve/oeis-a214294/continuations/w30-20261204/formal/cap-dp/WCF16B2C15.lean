import WCF16B2Data

namespace CapDP.Packed.WCF16B2.C15
open CapDP.SymbolicImage CapDP.WeightedImage CapDP.WeightedPhysical

theorem b0d0 : direct child (freeLayout 16)
    ⟨root 15 0,root 16 0,0⟩ 0=true := by decide +kernel

theorem b0d1 : direct child (freeLayout 16)
    ⟨root 15 0,root 16 1,0⟩ 1=true := by decide +kernel

theorem b0d2 : direct child (freeLayout 16)
    ⟨root 15 0,root 16 2,0⟩ 2=true := by decide +kernel

theorem b1d0 : direct child (freeLayout 16)
    ⟨root 15 1,root 16 1,0⟩ 0=true := by decide +kernel

theorem b1d1 : direct child (freeLayout 16)
    ⟨root 15 1,root 16 2,0⟩ 1=true := by decide +kernel

theorem b2d0 : direct child (freeLayout 16)
    ⟨root 15 2,root 16 2,0⟩ 0=true := by decide +kernel

end CapDP.Packed.WCF16B2.C15

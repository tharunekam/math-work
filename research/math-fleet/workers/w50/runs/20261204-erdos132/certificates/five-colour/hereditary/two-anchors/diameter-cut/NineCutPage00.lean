import NineCutData

namespace Erdos132.NineCut
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem p0 : ∀ j : Fin 64, fits (64*0+j.val) (witness (64*0+j.val)) = true := by
  decide +kernel

theorem p1 : ∀ j : Fin 64, fits (64*1+j.val) (witness (64*1+j.val)) = true := by
  decide +kernel

theorem p2 : ∀ j : Fin 64, fits (64*2+j.val) (witness (64*2+j.val)) = true := by
  decide +kernel

theorem p3 : ∀ j : Fin 64, fits (64*3+j.val) (witness (64*3+j.val)) = true := by
  decide +kernel

theorem p4 : ∀ j : Fin 64, fits (64*4+j.val) (witness (64*4+j.val)) = true := by
  decide +kernel

theorem p5 : ∀ j : Fin 64, fits (64*5+j.val) (witness (64*5+j.val)) = true := by
  decide +kernel

theorem p6 : ∀ j : Fin 64, fits (64*6+j.val) (witness (64*6+j.val)) = true := by
  decide +kernel

theorem p7 : ∀ j : Fin 64, fits (64*7+j.val) (witness (64*7+j.val)) = true := by
  decide +kernel

theorem p8 : ∀ j : Fin 64, fits (64*8+j.val) (witness (64*8+j.val)) = true := by
  decide +kernel

theorem p9 : ∀ j : Fin 64, fits (64*9+j.val) (witness (64*9+j.val)) = true := by
  decide +kernel

theorem p10 : ∀ j : Fin 64, fits (64*10+j.val) (witness (64*10+j.val)) = true := by
  decide +kernel

theorem p11 : ∀ j : Fin 64, fits (64*11+j.val) (witness (64*11+j.val)) = true := by
  decide +kernel

theorem p12 : ∀ j : Fin 64, fits (64*12+j.val) (witness (64*12+j.val)) = true := by
  decide +kernel

theorem p13 : ∀ j : Fin 64, fits (64*13+j.val) (witness (64*13+j.val)) = true := by
  decide +kernel

theorem p14 : ∀ j : Fin 64, fits (64*14+j.val) (witness (64*14+j.val)) = true := by
  decide +kernel

theorem p15 : ∀ j : Fin 64, fits (64*15+j.val) (witness (64*15+j.val)) = true := by
  decide +kernel

end Erdos132.NineCut
#print axioms Erdos132.NineCut.p15

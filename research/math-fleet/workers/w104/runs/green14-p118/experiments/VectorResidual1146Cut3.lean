import VectorCover
namespace Green14Packed.Sweep.Iteration.VectorResidual1146Cut3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pins : List (Fin 218 × Bool) := [(118,true),(217,true),(108,false),(109,false),(110,false),(111,false),(112,false),(113,false),(114,false),(115,false),(116,false),(117,false),(103,true),(90,false),(92,false),(94,false),(96,false),(98,false),(100,true),(84,false),(85,true),(72,false),(74,false),(76,true),(43,false),(61,true),(127,false),(142,false),(148,true)]
def tree : CubeCover := .split 86 (.split 99 (.split 138 (.leaf 0) (.leaf 1)) (.split 105 (.leaf 2) (.leaf 3))) (.split 169 (.split 122 (.leaf 4) (.leaf 5)) (.split 99 (.leaf 6) (.leaf 7)))
def reds : Nat := 0xff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000ff0000000000000000000100000000000000000000000000000010000000ff0000000000000000000000000400ff0000ff430000000000000000000000000fff0000000000000000ff0000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def blues : Nat := 0xc00000000000000000000000000000000000000000000000000000ff0000000200000000000000000000ff000000002000000000ffffffffffffffffffff00000800000000008cff00ff00ff00ff00ff000000f000ff000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem geometric_coverage :
    fastCover 8 reds blues tree (pinWidth 8 pins ⟨0,0,lowMask (1*8)⟩) = true := by decide +kernel
theorem geometry_closes :
    vectorCheck 8 6 9 reds blues = true := by decide +kernel
theorem case_closed : SolvedPins pins :=
  solveVectorCover 8 6 9 pins tree reds blues geometric_coverage geometry_closes
#print axioms case_closed
end Green14Packed.Sweep.Iteration.VectorResidual1146Cut3

import RankPiece070
import RankPiece071
import RankPiece072
import RankPiece073

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group07 (m : Nat) (hlo : 14336 ≤ m) (hhi : m < 16384) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut15360 : m < 15360
  · by_cases cut14848 : m < 14848
    · by_cases cut14592 : m < 14592
      · by_cases cut14464 : m < 14464
        · exact block_sound rowBlock112 (by omega) (by omega)
        · exact block_sound rowBlock113 (by omega) (by omega)
      · by_cases cut14720 : m < 14720
        · exact block_sound rowBlock114 (by omega) (by omega)
        · exact block_sound rowBlock115 (by omega) (by omega)
    · by_cases cut15104 : m < 15104
      · by_cases cut14976 : m < 14976
        · exact block_sound rowBlock116 (by omega) (by omega)
        · exact block_sound rowBlock117 (by omega) (by omega)
      · by_cases cut15232 : m < 15232
        · exact block_sound rowBlock118 (by omega) (by omega)
        · exact block_sound rowBlock119 (by omega) (by omega)
  · by_cases cut15872 : m < 15872
    · by_cases cut15616 : m < 15616
      · by_cases cut15488 : m < 15488
        · exact block_sound rowBlock120 (by omega) (by omega)
        · exact block_sound rowBlock121 (by omega) (by omega)
      · by_cases cut15744 : m < 15744
        · exact block_sound rowBlock122 (by omega) (by omega)
        · exact block_sound rowBlock123 (by omega) (by omega)
    · by_cases cut16128 : m < 16128
      · by_cases cut16000 : m < 16000
        · exact block_sound rowBlock124 (by omega) (by omega)
        · exact block_sound rowBlock125 (by omega) (by omega)
      · by_cases cut16256 : m < 16256
        · exact block_sound rowBlock126 (by omega) (by omega)
        · exact block_sound rowBlock127 (by omega) (by omega)

#print axioms group07

end FourTermInterval.Rank15

import RankPiece060
import RankPiece061
import RankPiece062
import RankPiece063

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group06 (m : Nat) (hlo : 12288 ≤ m) (hhi : m < 14336) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut13312 : m < 13312
  · by_cases cut12800 : m < 12800
    · by_cases cut12544 : m < 12544
      · by_cases cut12416 : m < 12416
        · exact block_sound rowBlock96 (by omega) (by omega)
        · exact block_sound rowBlock97 (by omega) (by omega)
      · by_cases cut12672 : m < 12672
        · exact block_sound rowBlock98 (by omega) (by omega)
        · exact block_sound rowBlock99 (by omega) (by omega)
    · by_cases cut13056 : m < 13056
      · by_cases cut12928 : m < 12928
        · exact block_sound rowBlock100 (by omega) (by omega)
        · exact block_sound rowBlock101 (by omega) (by omega)
      · by_cases cut13184 : m < 13184
        · exact block_sound rowBlock102 (by omega) (by omega)
        · exact block_sound rowBlock103 (by omega) (by omega)
  · by_cases cut13824 : m < 13824
    · by_cases cut13568 : m < 13568
      · by_cases cut13440 : m < 13440
        · exact block_sound rowBlock104 (by omega) (by omega)
        · exact block_sound rowBlock105 (by omega) (by omega)
      · by_cases cut13696 : m < 13696
        · exact block_sound rowBlock106 (by omega) (by omega)
        · exact block_sound rowBlock107 (by omega) (by omega)
    · by_cases cut14080 : m < 14080
      · by_cases cut13952 : m < 13952
        · exact block_sound rowBlock108 (by omega) (by omega)
        · exact block_sound rowBlock109 (by omega) (by omega)
      · by_cases cut14208 : m < 14208
        · exact block_sound rowBlock110 (by omega) (by omega)
        · exact block_sound rowBlock111 (by omega) (by omega)

#print axioms group06

end FourTermInterval.Rank15

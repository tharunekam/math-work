import RankPiece120
import RankPiece121
import RankPiece122
import RankPiece123

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group12 (m : Nat) (hlo : 24576 ≤ m) (hhi : m < 26624) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut25600 : m < 25600
  · by_cases cut25088 : m < 25088
    · by_cases cut24832 : m < 24832
      · by_cases cut24704 : m < 24704
        · exact block_sound rowBlock192 (by omega) (by omega)
        · exact block_sound rowBlock193 (by omega) (by omega)
      · by_cases cut24960 : m < 24960
        · exact block_sound rowBlock194 (by omega) (by omega)
        · exact block_sound rowBlock195 (by omega) (by omega)
    · by_cases cut25344 : m < 25344
      · by_cases cut25216 : m < 25216
        · exact block_sound rowBlock196 (by omega) (by omega)
        · exact block_sound rowBlock197 (by omega) (by omega)
      · by_cases cut25472 : m < 25472
        · exact block_sound rowBlock198 (by omega) (by omega)
        · exact block_sound rowBlock199 (by omega) (by omega)
  · by_cases cut26112 : m < 26112
    · by_cases cut25856 : m < 25856
      · by_cases cut25728 : m < 25728
        · exact block_sound rowBlock200 (by omega) (by omega)
        · exact block_sound rowBlock201 (by omega) (by omega)
      · by_cases cut25984 : m < 25984
        · exact block_sound rowBlock202 (by omega) (by omega)
        · exact block_sound rowBlock203 (by omega) (by omega)
    · by_cases cut26368 : m < 26368
      · by_cases cut26240 : m < 26240
        · exact block_sound rowBlock204 (by omega) (by omega)
        · exact block_sound rowBlock205 (by omega) (by omega)
      · by_cases cut26496 : m < 26496
        · exact block_sound rowBlock206 (by omega) (by omega)
        · exact block_sound rowBlock207 (by omega) (by omega)

#print axioms group12

end FourTermInterval.Rank15

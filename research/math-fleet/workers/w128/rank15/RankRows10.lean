import RankPiece100
import RankPiece101
import RankPiece102
import RankPiece103

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group10 (m : Nat) (hlo : 20480 ≤ m) (hhi : m < 22528) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut21504 : m < 21504
  · by_cases cut20992 : m < 20992
    · by_cases cut20736 : m < 20736
      · by_cases cut20608 : m < 20608
        · exact block_sound rowBlock160 (by omega) (by omega)
        · exact block_sound rowBlock161 (by omega) (by omega)
      · by_cases cut20864 : m < 20864
        · exact block_sound rowBlock162 (by omega) (by omega)
        · exact block_sound rowBlock163 (by omega) (by omega)
    · by_cases cut21248 : m < 21248
      · by_cases cut21120 : m < 21120
        · exact block_sound rowBlock164 (by omega) (by omega)
        · exact block_sound rowBlock165 (by omega) (by omega)
      · by_cases cut21376 : m < 21376
        · exact block_sound rowBlock166 (by omega) (by omega)
        · exact block_sound rowBlock167 (by omega) (by omega)
  · by_cases cut22016 : m < 22016
    · by_cases cut21760 : m < 21760
      · by_cases cut21632 : m < 21632
        · exact block_sound rowBlock168 (by omega) (by omega)
        · exact block_sound rowBlock169 (by omega) (by omega)
      · by_cases cut21888 : m < 21888
        · exact block_sound rowBlock170 (by omega) (by omega)
        · exact block_sound rowBlock171 (by omega) (by omega)
    · by_cases cut22272 : m < 22272
      · by_cases cut22144 : m < 22144
        · exact block_sound rowBlock172 (by omega) (by omega)
        · exact block_sound rowBlock173 (by omega) (by omega)
      · by_cases cut22400 : m < 22400
        · exact block_sound rowBlock174 (by omega) (by omega)
        · exact block_sound rowBlock175 (by omega) (by omega)

#print axioms group10

end FourTermInterval.Rank15

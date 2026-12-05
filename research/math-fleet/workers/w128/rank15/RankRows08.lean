import RankPiece080
import RankPiece081
import RankPiece082
import RankPiece083

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group08 (m : Nat) (hlo : 16384 ≤ m) (hhi : m < 18432) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut17408 : m < 17408
  · by_cases cut16896 : m < 16896
    · by_cases cut16640 : m < 16640
      · by_cases cut16512 : m < 16512
        · exact block_sound rowBlock128 (by omega) (by omega)
        · exact block_sound rowBlock129 (by omega) (by omega)
      · by_cases cut16768 : m < 16768
        · exact block_sound rowBlock130 (by omega) (by omega)
        · exact block_sound rowBlock131 (by omega) (by omega)
    · by_cases cut17152 : m < 17152
      · by_cases cut17024 : m < 17024
        · exact block_sound rowBlock132 (by omega) (by omega)
        · exact block_sound rowBlock133 (by omega) (by omega)
      · by_cases cut17280 : m < 17280
        · exact block_sound rowBlock134 (by omega) (by omega)
        · exact block_sound rowBlock135 (by omega) (by omega)
  · by_cases cut17920 : m < 17920
    · by_cases cut17664 : m < 17664
      · by_cases cut17536 : m < 17536
        · exact block_sound rowBlock136 (by omega) (by omega)
        · exact block_sound rowBlock137 (by omega) (by omega)
      · by_cases cut17792 : m < 17792
        · exact block_sound rowBlock138 (by omega) (by omega)
        · exact block_sound rowBlock139 (by omega) (by omega)
    · by_cases cut18176 : m < 18176
      · by_cases cut18048 : m < 18048
        · exact block_sound rowBlock140 (by omega) (by omega)
        · exact block_sound rowBlock141 (by omega) (by omega)
      · by_cases cut18304 : m < 18304
        · exact block_sound rowBlock142 (by omega) (by omega)
        · exact block_sound rowBlock143 (by omega) (by omega)

#print axioms group08

end FourTermInterval.Rank15

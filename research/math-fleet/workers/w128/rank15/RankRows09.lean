import RankPiece090
import RankPiece091
import RankPiece092
import RankPiece093

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group09 (m : Nat) (hlo : 18432 ≤ m) (hhi : m < 20480) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut19456 : m < 19456
  · by_cases cut18944 : m < 18944
    · by_cases cut18688 : m < 18688
      · by_cases cut18560 : m < 18560
        · exact block_sound rowBlock144 (by omega) (by omega)
        · exact block_sound rowBlock145 (by omega) (by omega)
      · by_cases cut18816 : m < 18816
        · exact block_sound rowBlock146 (by omega) (by omega)
        · exact block_sound rowBlock147 (by omega) (by omega)
    · by_cases cut19200 : m < 19200
      · by_cases cut19072 : m < 19072
        · exact block_sound rowBlock148 (by omega) (by omega)
        · exact block_sound rowBlock149 (by omega) (by omega)
      · by_cases cut19328 : m < 19328
        · exact block_sound rowBlock150 (by omega) (by omega)
        · exact block_sound rowBlock151 (by omega) (by omega)
  · by_cases cut19968 : m < 19968
    · by_cases cut19712 : m < 19712
      · by_cases cut19584 : m < 19584
        · exact block_sound rowBlock152 (by omega) (by omega)
        · exact block_sound rowBlock153 (by omega) (by omega)
      · by_cases cut19840 : m < 19840
        · exact block_sound rowBlock154 (by omega) (by omega)
        · exact block_sound rowBlock155 (by omega) (by omega)
    · by_cases cut20224 : m < 20224
      · by_cases cut20096 : m < 20096
        · exact block_sound rowBlock156 (by omega) (by omega)
        · exact block_sound rowBlock157 (by omega) (by omega)
      · by_cases cut20352 : m < 20352
        · exact block_sound rowBlock158 (by omega) (by omega)
        · exact block_sound rowBlock159 (by omega) (by omega)

#print axioms group09

end FourTermInterval.Rank15

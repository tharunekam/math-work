import RankPiece110
import RankPiece111
import RankPiece112
import RankPiece113

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group11 (m : Nat) (hlo : 22528 ≤ m) (hhi : m < 24576) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut23552 : m < 23552
  · by_cases cut23040 : m < 23040
    · by_cases cut22784 : m < 22784
      · by_cases cut22656 : m < 22656
        · exact block_sound rowBlock176 (by omega) (by omega)
        · exact block_sound rowBlock177 (by omega) (by omega)
      · by_cases cut22912 : m < 22912
        · exact block_sound rowBlock178 (by omega) (by omega)
        · exact block_sound rowBlock179 (by omega) (by omega)
    · by_cases cut23296 : m < 23296
      · by_cases cut23168 : m < 23168
        · exact block_sound rowBlock180 (by omega) (by omega)
        · exact block_sound rowBlock181 (by omega) (by omega)
      · by_cases cut23424 : m < 23424
        · exact block_sound rowBlock182 (by omega) (by omega)
        · exact block_sound rowBlock183 (by omega) (by omega)
  · by_cases cut24064 : m < 24064
    · by_cases cut23808 : m < 23808
      · by_cases cut23680 : m < 23680
        · exact block_sound rowBlock184 (by omega) (by omega)
        · exact block_sound rowBlock185 (by omega) (by omega)
      · by_cases cut23936 : m < 23936
        · exact block_sound rowBlock186 (by omega) (by omega)
        · exact block_sound rowBlock187 (by omega) (by omega)
    · by_cases cut24320 : m < 24320
      · by_cases cut24192 : m < 24192
        · exact block_sound rowBlock188 (by omega) (by omega)
        · exact block_sound rowBlock189 (by omega) (by omega)
      · by_cases cut24448 : m < 24448
        · exact block_sound rowBlock190 (by omega) (by omega)
        · exact block_sound rowBlock191 (by omega) (by omega)

#print axioms group11

end FourTermInterval.Rank15

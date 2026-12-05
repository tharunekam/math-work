import RankPiece130
import RankPiece131
import RankPiece132
import RankPiece133

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group13 (m : Nat) (hlo : 26624 ≤ m) (hhi : m < 28672) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut27648 : m < 27648
  · by_cases cut27136 : m < 27136
    · by_cases cut26880 : m < 26880
      · by_cases cut26752 : m < 26752
        · exact block_sound rowBlock208 (by omega) (by omega)
        · exact block_sound rowBlock209 (by omega) (by omega)
      · by_cases cut27008 : m < 27008
        · exact block_sound rowBlock210 (by omega) (by omega)
        · exact block_sound rowBlock211 (by omega) (by omega)
    · by_cases cut27392 : m < 27392
      · by_cases cut27264 : m < 27264
        · exact block_sound rowBlock212 (by omega) (by omega)
        · exact block_sound rowBlock213 (by omega) (by omega)
      · by_cases cut27520 : m < 27520
        · exact block_sound rowBlock214 (by omega) (by omega)
        · exact block_sound rowBlock215 (by omega) (by omega)
  · by_cases cut28160 : m < 28160
    · by_cases cut27904 : m < 27904
      · by_cases cut27776 : m < 27776
        · exact block_sound rowBlock216 (by omega) (by omega)
        · exact block_sound rowBlock217 (by omega) (by omega)
      · by_cases cut28032 : m < 28032
        · exact block_sound rowBlock218 (by omega) (by omega)
        · exact block_sound rowBlock219 (by omega) (by omega)
    · by_cases cut28416 : m < 28416
      · by_cases cut28288 : m < 28288
        · exact block_sound rowBlock220 (by omega) (by omega)
        · exact block_sound rowBlock221 (by omega) (by omega)
      · by_cases cut28544 : m < 28544
        · exact block_sound rowBlock222 (by omega) (by omega)
        · exact block_sound rowBlock223 (by omega) (by omega)

#print axioms group13

end FourTermInterval.Rank15

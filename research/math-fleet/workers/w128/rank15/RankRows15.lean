import RankPiece150
import RankPiece151
import RankPiece152
import RankPiece153

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group15 (m : Nat) (hlo : 30720 ≤ m) (hhi : m < 32768) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut31744 : m < 31744
  · by_cases cut31232 : m < 31232
    · by_cases cut30976 : m < 30976
      · by_cases cut30848 : m < 30848
        · exact block_sound rowBlock240 (by omega) (by omega)
        · exact block_sound rowBlock241 (by omega) (by omega)
      · by_cases cut31104 : m < 31104
        · exact block_sound rowBlock242 (by omega) (by omega)
        · exact block_sound rowBlock243 (by omega) (by omega)
    · by_cases cut31488 : m < 31488
      · by_cases cut31360 : m < 31360
        · exact block_sound rowBlock244 (by omega) (by omega)
        · exact block_sound rowBlock245 (by omega) (by omega)
      · by_cases cut31616 : m < 31616
        · exact block_sound rowBlock246 (by omega) (by omega)
        · exact block_sound rowBlock247 (by omega) (by omega)
  · by_cases cut32256 : m < 32256
    · by_cases cut32000 : m < 32000
      · by_cases cut31872 : m < 31872
        · exact block_sound rowBlock248 (by omega) (by omega)
        · exact block_sound rowBlock249 (by omega) (by omega)
      · by_cases cut32128 : m < 32128
        · exact block_sound rowBlock250 (by omega) (by omega)
        · exact block_sound rowBlock251 (by omega) (by omega)
    · by_cases cut32512 : m < 32512
      · by_cases cut32384 : m < 32384
        · exact block_sound rowBlock252 (by omega) (by omega)
        · exact block_sound rowBlock253 (by omega) (by omega)
      · by_cases cut32640 : m < 32640
        · exact block_sound rowBlock254 (by omega) (by omega)
        · exact block_sound rowBlock255 (by omega) (by omega)

#print axioms group15

end FourTermInterval.Rank15

import RankPiece140
import RankPiece141
import RankPiece142
import RankPiece143

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem group14 (m : Nat) (hlo : 28672 ≤ m) (hhi : m < 30720) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut29696 : m < 29696
  · by_cases cut29184 : m < 29184
    · by_cases cut28928 : m < 28928
      · by_cases cut28800 : m < 28800
        · exact block_sound rowBlock224 (by omega) (by omega)
        · exact block_sound rowBlock225 (by omega) (by omega)
      · by_cases cut29056 : m < 29056
        · exact block_sound rowBlock226 (by omega) (by omega)
        · exact block_sound rowBlock227 (by omega) (by omega)
    · by_cases cut29440 : m < 29440
      · by_cases cut29312 : m < 29312
        · exact block_sound rowBlock228 (by omega) (by omega)
        · exact block_sound rowBlock229 (by omega) (by omega)
      · by_cases cut29568 : m < 29568
        · exact block_sound rowBlock230 (by omega) (by omega)
        · exact block_sound rowBlock231 (by omega) (by omega)
  · by_cases cut30208 : m < 30208
    · by_cases cut29952 : m < 29952
      · by_cases cut29824 : m < 29824
        · exact block_sound rowBlock232 (by omega) (by omega)
        · exact block_sound rowBlock233 (by omega) (by omega)
      · by_cases cut30080 : m < 30080
        · exact block_sound rowBlock234 (by omega) (by omega)
        · exact block_sound rowBlock235 (by omega) (by omega)
    · by_cases cut30464 : m < 30464
      · by_cases cut30336 : m < 30336
        · exact block_sound rowBlock236 (by omega) (by omega)
        · exact block_sound rowBlock237 (by omega) (by omega)
      · by_cases cut30592 : m < 30592
        · exact block_sound rowBlock238 (by omega) (by omega)
        · exact block_sound rowBlock239 (by omega) (by omega)

#print axioms group14

end FourTermInterval.Rank15

import RankRows00
import RankRows01
import RankRows02
import RankRows03
import RankRows04
import RankRows05
import RankRows06
import RankRows07
import RankRows08
import RankRows09
import RankRows10
import RankRows11
import RankRows12
import RankRows13
import RankRows14
import RankRows15

namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem allRows (m : Nat) (hm : m < 32768) : MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut16384 : m < 16384
  · by_cases cut8192 : m < 8192
    · by_cases cut4096 : m < 4096
      · by_cases cut2048 : m < 2048
        · exact group00 m (by omega) (by omega)
        · exact group01 m (by omega) (by omega)
      · by_cases cut6144 : m < 6144
        · exact group02 m (by omega) (by omega)
        · exact group03 m (by omega) (by omega)
    · by_cases cut12288 : m < 12288
      · by_cases cut10240 : m < 10240
        · exact group04 m (by omega) (by omega)
        · exact group05 m (by omega) (by omega)
      · by_cases cut14336 : m < 14336
        · exact group06 m (by omega) (by omega)
        · exact group07 m (by omega) (by omega)
  · by_cases cut24576 : m < 24576
    · by_cases cut20480 : m < 20480
      · by_cases cut18432 : m < 18432
        · exact group08 m (by omega) (by omega)
        · exact group09 m (by omega) (by omega)
      · by_cases cut22528 : m < 22528
        · exact group10 m (by omega) (by omega)
        · exact group11 m (by omega) (by omega)
    · by_cases cut28672 : m < 28672
      · by_cases cut26624 : m < 26624
        · exact group12 m (by omega) (by omega)
        · exact group13 m (by omega) (by omega)
      · by_cases cut30720 : m < 30720
        · exact group14 m (by omega) (by omega)
        · exact group15 m (by omega) (by omega)

/-- Every progression-free subset of a fifteen-position availability mask
has size at most its lookup-table rank. -/
theorem upper {s : Nat → Bool} (m : Nat) (hm : m < 32768)
    (hf : Free s 15) (hc : ∀ i, i < 15 → s i = true → m.testBit i = true) :
    count s 0 15 ≤ rank m :=
  MaskRank.sound allRows m hm hf hc

#print axioms allRows
#print axioms upper

end FourTermInterval.Rank15

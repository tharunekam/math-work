import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p24 := Packet 31998557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_0 : p24 0 16 2616542 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_1 : p24 0 20 2800241 := extend 4 183699 h24_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_2 : p24 0 25 2976934 := extend 5 176693 h24_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_3 : p24 0 30 3107691 := extend 5 130757 h24_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_4 : p24 0 36 3231268 := extend 6 123577 h24_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_5 : p24 0 42 3330898 := extend 6 99630 h24_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_6 : p24 0 48 3411850 := extend 6 80952 h24_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_7 : p24 0 53 3470333 := extend 5 58483 h24_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_8 : p24 0 58 3523107 := extend 5 52774 h24_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_9 : p24 0 122 3942486 := extend 64 419379 h24_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_10 : p24 0 186 4170173 := extend 64 227687 h24_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_11 : p24 0 250 4321020 := extend 64 150847 h24_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_12 : p24 0 314 4429480 := extend 64 108460 h24_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_13 : p24 0 378 4509543 := extend 64 80063 h24_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_14 : p24 0 442 4569487 := extend 64 59944 h24_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_15 : p24 0 506 4613307 := extend 64 43820 h24_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_16 : p24 0 570 4644279 := extend 64 30972 h24_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_17 : p24 0 634 4664164 := extend 64 19885 h24_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_18 : p24 0 698 4674262 := extend 64 10098 h24_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h24_19 : p24 0 739 4676074 := extend 41 1812 h24_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_31998557 : prime 1973720 = 31998557 :=
  ranked 739 31998557 1973720 4676074 (certify 31998557 (by decide +kernel)) (by decide +kernel)
    h24_19 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

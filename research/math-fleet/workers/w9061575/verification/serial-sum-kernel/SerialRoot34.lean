import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p34 := Packet 86192441

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_0 : p34 0 14 6737768 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_1 : p34 0 18 7314003 := extend 4 576235 h34_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_2 : p34 0 21 7644938 := extend 3 330935 h34_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_3 : p34 0 23 7840295 := extend 2 195357 h34_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_4 : p34 0 25 8021431 := extend 2 181136 h34_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_5 : p34 0 27 8174180 := extend 2 152749 h34_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_6 : p34 0 30 8378504 := extend 3 204324 h34_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_7 : p34 0 33 8558171 := extend 3 179667 h34_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_8 : p34 0 36 8717340 := extend 3 159169 h34_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_9 : p34 0 39 8860299 := extend 3 142959 h34_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_10 : p34 0 42 8990608 := extend 3 130309 h34_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_11 : p34 0 45 9104622 := extend 3 114014 h34_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_12 : p34 0 48 9211315 := extend 3 106693 h34_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_13 : p34 0 51 9308353 := extend 3 97038 h34_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_14 : p34 0 55 9427315 := extend 4 118962 h34_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_15 : p34 0 58 9509266 := extend 3 81951 h34_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_16 : p34 0 61 9585236 := extend 3 75970 h34_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_17 : p34 0 64 9655008 := extend 3 69772 h34_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_18 : p34 0 68 9742387 := extend 4 87379 h34_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_19 : p34 0 71 9803847 := extend 3 61460 h34_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_20 : p34 0 74 9862427 := extend 3 58580 h34_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_21 : p34 0 78 9935969 := extend 4 73542 h34_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_22 : p34 0 142 10763961 := extend 64 827992 h34_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_23 : p34 0 206 11261530 := extend 64 497569 h34_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_24 : p34 0 270 11612165 := extend 64 350635 h34_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_25 : p34 0 334 11877333 := extend 64 265168 h34_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_26 : p34 0 398 12087204 := extend 64 209871 h34_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_27 : p34 0 462 12257451 := extend 64 170247 h34_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_28 : p34 0 526 12397339 := extend 64 139888 h34_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_29 : p34 0 590 12513272 := extend 64 115933 h34_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_30 : p34 0 654 12608944 := extend 64 95672 h34_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_31 : p34 0 718 12687738 := extend 64 78794 h34_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_32 : p34 0 782 12751863 := extend 64 64125 h34_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_33 : p34 0 846 12803119 := extend 64 51256 h34_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_34 : p34 0 910 12842621 := extend 64 39502 h34_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_35 : p34 0 974 12871223 := extend 64 28602 h34_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_36 : p34 0 1038 12890314 := extend 64 19091 h34_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_37 : p34 0 1102 12900336 := extend 64 10022 h34_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h34_38 : p34 0 1145 12902264 := extend 43 1928 h34_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_86192441 : prime 5009004 = 86192441 :=
  ranked 1145 86192441 5009004 12902264 (certify 86192441 (by decide +kernel)) (by decide +kernel)
    h34_38 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

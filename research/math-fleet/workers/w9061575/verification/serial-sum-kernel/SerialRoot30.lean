import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p30 := Packet 65449247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_0 : p30 0 15 5236127 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_1 : p30 0 19 5644911 := extend 4 408784 h30_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_2 : p30 0 22 5881305 := extend 3 236394 h30_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_3 : p30 0 25 6090896 := extend 3 209591 h30_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_4 : p30 0 28 6260271 := extend 3 169375 h30_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_5 : p30 0 31 6408636 := extend 3 148365 h30_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_6 : p30 0 34 6538868 := extend 3 130232 h30_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_7 : p30 0 38 6690485 := extend 4 151617 h30_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_8 : p30 0 42 6823745 := extend 4 133260 h30_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_9 : p30 0 46 6937419 := extend 4 113674 h30_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_10 : p30 0 50 7040062 := extend 4 102643 h30_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_11 : p30 0 54 7132057 := extend 4 91995 h30_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_12 : p30 0 58 7216142 := extend 4 84085 h30_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_13 : p30 0 62 7292035 := extend 4 75893 h30_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_14 : p30 0 66 7361126 := extend 4 69091 h30_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_15 : p30 0 70 7425607 := extend 4 64481 h30_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_16 : p30 0 124 8043602 := extend 54 617995 h30_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_17 : p30 0 188 8479375 := extend 64 435773 h30_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_18 : p30 0 252 8774920 := extend 64 295545 h30_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_19 : p30 0 316 8994209 := extend 64 219289 h30_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_20 : p30 0 380 9163945 := extend 64 169736 h30_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_21 : p30 0 444 9299628 := extend 64 135683 h30_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_22 : p30 0 508 9408124 := extend 64 108496 h30_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_23 : p30 0 572 9496478 := extend 64 88354 h30_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_24 : p30 0 636 9567264 := extend 64 70786 h30_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_25 : p30 0 700 9623216 := extend 64 55952 h30_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_26 : p30 0 764 9666152 := extend 64 42936 h30_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_27 : p30 0 828 9698194 := extend 64 32042 h30_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_28 : p30 0 892 9719951 := extend 64 21757 h30_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_29 : p30 0 956 9732017 := extend 64 12066 h30_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h30_30 : p30 0 1012 9735347 := extend 56 3330 h30_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_65449247 : prime 3865512 = 65449247 :=
  ranked 1012 65449247 3865512 9735347 (certify 65449247 (by decide +kernel)) (by decide +kernel)
    h30_30 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

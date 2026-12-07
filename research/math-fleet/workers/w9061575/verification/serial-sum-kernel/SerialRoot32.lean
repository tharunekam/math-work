import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p32 := Packet 68536547

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_0 : p32 0 15 5483072 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_1 : p32 0 19 5911110 := extend 4 428038 h32_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_2 : p32 0 22 6158685 := extend 3 247575 h32_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_3 : p32 0 25 6378205 := extend 3 219520 h32_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_4 : p32 0 28 6555688 := extend 3 177483 h32_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_5 : p32 0 31 6711148 := extend 3 155460 h32_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_6 : p32 0 34 6847644 := extend 3 136496 h32_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_7 : p32 0 37 6969369 := extend 3 121725 h32_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_8 : p32 0 41 7113546 := extend 4 144177 h32_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_9 : p32 0 45 7236462 := extend 4 122916 h32_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_10 : p32 0 49 7347302 := extend 4 110840 h32_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_11 : p32 0 53 7445953 := extend 4 98651 h32_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_12 : p32 0 57 7536571 := extend 4 90618 h32_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_13 : p32 0 61 7617723 := extend 4 81152 h32_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_14 : p32 0 65 7691258 := extend 4 73535 h32_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_15 : p32 0 69 7759962 := extend 4 68704 h32_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_16 : p32 0 73 7824222 := extend 4 64260 h32_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_17 : p32 0 137 8531089 := extend 64 706867 h32_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_18 : p32 0 201 8947042 := extend 64 415953 h32_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_19 : p32 0 265 9236376 := extend 64 289334 h32_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_20 : p32 0 329 9453200 := extend 64 216824 h32_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_21 : p32 0 393 9622756 := extend 64 169556 h32_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_22 : p32 0 457 9758997 := extend 64 136241 h32_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_23 : p32 0 521 9868667 := extend 64 109670 h32_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_24 : p32 0 585 9958257 := extend 64 89590 h32_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_25 : p32 0 649 10030243 := extend 64 71986 h32_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_26 : p32 0 713 10087482 := extend 64 57239 h32_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_27 : p32 0 777 10131788 := extend 64 44306 h32_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_28 : p32 0 841 10164918 := extend 64 33130 h32_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_29 : p32 0 905 10187878 := extend 64 22960 h32_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_30 : p32 0 969 10201077 := extend 64 13199 h32_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h32_31 : p32 0 1033 10205376 := extend 64 4299 h32_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_68536547 : prime 4037022 = 68536547 :=
  ranked 1033 68536547 4037022 10205376 (certify 68536547 (by decide +kernel)) (by decide +kernel)
    h32_31 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

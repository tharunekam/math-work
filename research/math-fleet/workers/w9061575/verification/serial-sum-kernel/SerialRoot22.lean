import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p22 := Packet 30617891

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_0 : p22 0 16 2503676 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_1 : p22 0 20 2679403 := extend 4 175727 h22_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_2 : p22 0 25 2848391 := extend 5 168988 h22_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_3 : p22 0 31 2995297 := extend 6 146906 h22_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_4 : p22 0 37 3108905 := extend 6 113608 h22_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_5 : p22 0 43 3200392 := extend 6 91487 h22_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_6 : p22 0 49 3276011 := extend 6 75619 h22_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_7 : p22 0 55 3341170 := extend 6 65159 h22_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_8 : p22 0 119 3760427 := extend 64 419257 h22_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_9 : p22 0 183 3983981 := extend 64 223554 h22_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_10 : p22 0 247 4130924 := extend 64 146943 h22_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_11 : p22 0 311 4236081 := extend 64 105157 h22_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_12 : p22 0 375 4313301 := extend 64 77220 h22_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_13 : p22 0 439 4370862 := extend 64 57561 h22_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_14 : p22 0 503 4412387 := extend 64 41525 h22_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_15 : p22 0 567 4441417 := extend 64 29030 h22_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_16 : p22 0 631 4459602 := extend 64 18185 h22_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_17 : p22 0 695 4468141 := extend 64 8539 h22_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h22_18 : p22 0 727 4469065 := extend 32 924 h22_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_30617891 : prime 1893825 = 30617891 :=
  ranked 727 30617891 1893825 4469065 (certify 30617891 (by decide +kernel)) (by decide +kernel)
    h22_18 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

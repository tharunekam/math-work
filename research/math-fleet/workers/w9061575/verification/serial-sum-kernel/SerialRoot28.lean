import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p28 := Packet 45761069

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_0 : p28 0 16 3741592 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_1 : p28 0 20 4004560 := extend 4 262968 h28_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_2 : p28 0 23 4162512 := extend 3 157952 h28_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_3 : p28 0 27 4338735 := extend 4 176223 h28_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_4 : p28 0 31 4479235 := extend 4 140500 h28_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_5 : p28 0 35 4597532 := extend 4 118297 h28_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_6 : p28 0 40 4722703 := extend 5 125171 h28_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_7 : p28 0 45 4827376 := extend 5 104673 h28_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_8 : p28 0 50 4918046 := extend 5 90670 h28_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_9 : p28 0 55 4997600 := extend 5 79554 h28_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_10 : p28 0 60 5068616 := extend 5 71016 h28_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_11 : p28 0 65 5131969 := extend 5 63353 h28_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_12 : p28 0 129 5665994 := extend 64 534025 h28_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_13 : p28 0 193 5968017 := extend 64 302023 h28_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_14 : p28 0 257 6173193 := extend 64 205176 h28_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_15 : p28 0 321 6324122 := extend 64 150929 h28_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_16 : p28 0 385 6438914 := extend 64 114792 h28_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_17 : p28 0 449 6528622 := extend 64 89708 h28_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_18 : p28 0 513 6598035 := extend 64 69413 h28_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_19 : p28 0 577 6651628 := extend 64 53593 h28_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_20 : p28 0 641 6691944 := extend 64 40316 h28_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_21 : p28 0 705 6720218 := extend 64 28274 h28_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_22 : p28 0 769 6738173 := extend 64 17955 h28_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_23 : p28 0 833 6746946 := extend 64 8773 h28_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h28_24 : p28 0 866 6748122 := extend 33 1176 h28_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_45761069 : prime 2761542 = 45761069 :=
  ranked 866 45761069 2761542 6748122 (certify 45761069 (by decide +kernel)) (by decide +kernel)
    h28_24 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

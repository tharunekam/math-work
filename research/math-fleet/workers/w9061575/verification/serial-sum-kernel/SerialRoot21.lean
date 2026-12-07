import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p21 := Packet 30515897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_0 : p21 0 16 2495326 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_1 : p21 0 21 2706745 := extend 5 211419 h21_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_2 : p21 0 26 2866114 := extend 5 159369 h21_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_3 : p21 0 32 3006088 := extend 6 139974 h21_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_4 : p21 0 38 3114818 := extend 6 108730 h21_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_5 : p21 0 44 3202918 := extend 6 88100 h21_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_6 : p21 0 49 3265086 := extend 5 62168 h21_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_7 : p21 0 55 3330045 := extend 6 64959 h21_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_8 : p21 0 119 3748037 := extend 64 417992 h21_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_9 : p21 0 183 3970915 := extend 64 222878 h21_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_10 : p21 0 247 4117385 := extend 64 146470 h21_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_11 : p21 0 311 4222182 := extend 64 104797 h21_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_12 : p21 0 375 4299107 := extend 64 76925 h21_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_13 : p21 0 439 4356436 := extend 64 57329 h21_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_14 : p21 0 503 4397737 := extend 64 41301 h21_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_15 : p21 0 567 4426597 := extend 64 28860 h21_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_16 : p21 0 631 4444610 := extend 64 18013 h21_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_17 : p21 0 695 4452997 := extend 64 8387 h21_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h21_18 : p21 0 725 4453854 := extend 30 857 h21_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_30515897 : prime 1887840 = 30515897 :=
  ranked 725 30515897 1887840 4453854 (certify 30515897 (by decide +kernel)) (by decide +kernel)
    h21_18 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

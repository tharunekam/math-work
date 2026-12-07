import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p5 := Packet 817757

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_0 : p5 0 64 94859 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_1 : p5 0 128 104303 := extend 64 9444 h5_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h5_2 : p5 0 149 104826 := extend 21 523 h5_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_817757 : prime 65250 = 817757 :=
  ranked 149 817757 65250 104826 (certify 817757 (by decide +kernel)) (by decide +kernel)
    h5_2 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

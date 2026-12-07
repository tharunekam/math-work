import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p11 := Packet 6428957

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_0 : p11 0 20 561785 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_1 : p11 0 33 635183 := extend 13 73398 h11_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_2 : p11 0 97 778383 := extend 64 143200 h11_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_3 : p11 0 161 838944 := extend 64 60561 h11_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_4 : p11 0 225 871902 := extend 64 32958 h11_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_5 : p11 0 289 889367 := extend 64 17465 h11_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_6 : p11 0 353 895812 := extend 64 6445 h11_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h11_7 : p11 0 365 896007 := extend 12 195 h11_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_6428957 : prime 440249 = 6428957 :=
  ranked 365 6428957 440249 896007 (certify 6428957 (by decide +kernel)) (by decide +kernel)
    h11_7 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots

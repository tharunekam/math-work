import AllSquareTriples
import TripleFullP000
import TripleFullP010
import TripleFullP003
import TripleFullP017
import TripleFullP001
import TripleFullP002
import TripleFullP007
import TripleFullP004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p32069 : Nat.Prime 32069 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,8017])
    ⟨p2,p2,p8017,True.intro⟩ (by decide +kernel)

theorem p32117 : Nat.Prime 32117 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,31,37])
    ⟨p2,p2,p7,p31,p37,True.intro⟩ (by decide +kernel)

theorem p32119 : Nat.Prime 32119 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,53,101])
    ⟨p2,p3,p53,p101,True.intro⟩ (by decide +kernel)

theorem p32159 : Nat.Prime 32159 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,7,2297])
    ⟨p2,p7,p2297,True.intro⟩ (by decide +kernel)

theorem p32173 : Nat.Prime 32173 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,7,383])
    ⟨p2,p2,p3,p7,p383,True.intro⟩ (by decide +kernel)

theorem p32183 : Nat.Prime 32183 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,16091])
    ⟨p2,p16091,True.intro⟩ (by decide +kernel)

theorem p32189 : Nat.Prime 32189 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,619])
    ⟨p2,p2,p13,p619,True.intro⟩ (by decide +kernel)

theorem p32233 : Nat.Prime 32233 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,17,79])
    ⟨p2,p2,p2,p3,p17,p79,True.intro⟩ (by decide +kernel)

theorem p32237 : Nat.Prime 32237 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,8059])
    ⟨p2,p2,p8059,True.intro⟩ (by decide +kernel)

theorem p32297 : Nat.Prime 32297 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,11,367])
    ⟨p2,p2,p2,p11,p367,True.intro⟩ (by decide +kernel)

theorem p32299 : Nat.Prime 32299 :=
  prime_packet (g:=12) (width:=16) (qs:=[2,3,7,769])
    ⟨p2,p3,p7,p769,True.intro⟩ (by decide +kernel)

theorem p32321 : Nat.Prime 32321 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,2,2,2,5,101])
    ⟨p2,p2,p2,p2,p2,p2,p5,p101,True.intro⟩ (by decide +kernel)

theorem p32327 : Nat.Prime 32327 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,2309])
    ⟨p2,p7,p2309,True.intro⟩ (by decide +kernel)

theorem p32363 : Nat.Prime 32363 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,1471])
    ⟨p2,p11,p1471,True.intro⟩ (by decide +kernel)

theorem p32401 : Nat.Prime 32401 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,3,3,3,5,5])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p5,p5,True.intro⟩ (by decide +kernel)

theorem p32411 : Nat.Prime 32411 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,7,463])
    ⟨p2,p5,p7,p463,True.intro⟩ (by decide +kernel)

theorem p32413 : Nat.Prime 32413 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,37,73])
    ⟨p2,p2,p3,p37,p73,True.intro⟩ (by decide +kernel)

theorem p32467 : Nat.Prime 32467 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,773])
    ⟨p2,p3,p7,p773,True.intro⟩ (by decide +kernel)

theorem p32479 : Nat.Prime 32479 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,5413])
    ⟨p2,p3,p5413,True.intro⟩ (by decide +kernel)

theorem p32491 : Nat.Prime 32491 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,5,19,19])
    ⟨p2,p3,p3,p5,p19,p19,True.intro⟩ (by decide +kernel)

theorem p32497 : Nat.Prime 32497 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,677])
    ⟨p2,p2,p2,p2,p3,p677,True.intro⟩ (by decide +kernel)

theorem p32503 : Nat.Prime 32503 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5417])
    ⟨p2,p3,p5417,True.intro⟩ (by decide +kernel)

theorem p32531 : Nat.Prime 32531 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,3253])
    ⟨p2,p5,p3253,True.intro⟩ (by decide +kernel)

theorem p32537 : Nat.Prime 32537 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,7,83])
    ⟨p2,p2,p2,p7,p7,p83,True.intro⟩ (by decide +kernel)

theorem p32561 : Nat.Prime 32561 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,2,5,11,37])
    ⟨p2,p2,p2,p2,p5,p11,p37,True.intro⟩ (by decide +kernel)

theorem p32563 : Nat.Prime 32563 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,3,3,67])
    ⟨p2,p3,p3,p3,p3,p3,p67,True.intro⟩ (by decide +kernel)

theorem p32609 : Nat.Prime 32609 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,1019])
    ⟨p2,p2,p2,p2,p2,p1019,True.intro⟩ (by decide +kernel)

theorem p32611 : Nat.Prime 32611 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,1087])
    ⟨p2,p3,p5,p1087,True.intro⟩ (by decide +kernel)

theorem p32621 : Nat.Prime 32621 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,7,233])
    ⟨p2,p2,p5,p7,p233,True.intro⟩ (by decide +kernel)

theorem p32653 : Nat.Prime 32653 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,907])
    ⟨p2,p2,p3,p3,p907,True.intro⟩ (by decide +kernel)

theorem p32693 : Nat.Prime 32693 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,743])
    ⟨p2,p2,p11,p743,True.intro⟩ (by decide +kernel)

theorem p32749 : Nat.Prime 32749 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,2729])
    ⟨p2,p2,p3,p2729,True.intro⟩ (by decide +kernel)

theorem p32803 : Nat.Prime 32803 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,7,11,71])
    ⟨p2,p3,p7,p11,p71,True.intro⟩ (by decide +kernel)

theorem p32831 : Nat.Prime 32831 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,5,7,7,67])
    ⟨p2,p5,p7,p7,p67,True.intro⟩ (by decide +kernel)

theorem p32833 : Nat.Prime 32833 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,3,3,3,19])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p19,True.intro⟩ (by decide +kernel)

theorem p32839 : Nat.Prime 32839 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,13,421])
    ⟨p2,p3,p13,p421,True.intro⟩ (by decide +kernel)

theorem p32869 : Nat.Prime 32869 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,3,11,83])
    ⟨p2,p2,p3,p3,p11,p83,True.intro⟩ (by decide +kernel)

theorem p32933 : Nat.Prime 32933 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8233])
    ⟨p2,p2,p8233,True.intro⟩ (by decide +kernel)

theorem p32939 : Nat.Prime 32939 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,43,383])
    ⟨p2,p43,p383,True.intro⟩ (by decide +kernel)

theorem p32957 : Nat.Prime 32957 :=
  prime_packet (g:=12) (width:=17) (qs:=[2,2,7,11,107])
    ⟨p2,p2,p7,p11,p107,True.intro⟩ (by decide +kernel)

theorem p32969 : Nat.Prime 32969 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,13,317])
    ⟨p2,p2,p2,p13,p317,True.intro⟩ (by decide +kernel)

theorem p32971 : Nat.Prime 32971 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,3,5,7,157])
    ⟨p2,p3,p5,p7,p157,True.intro⟩ (by decide +kernel)

theorem p32983 : Nat.Prime 32983 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,23,239])
    ⟨p2,p3,p23,p239,True.intro⟩ (by decide +kernel)

theorem p33013 : Nat.Prime 33013 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,7,131])
    ⟨p2,p2,p3,p3,p7,p131,True.intro⟩ (by decide +kernel)

theorem p33023 : Nat.Prime 33023 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,19,79])
    ⟨p2,p11,p19,p79,True.intro⟩ (by decide +kernel)

theorem p33037 : Nat.Prime 33037 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,2753])
    ⟨p2,p2,p3,p2753,True.intro⟩ (by decide +kernel)

theorem p33049 : Nat.Prime 33049 :=
  prime_packet (g:=29) (width:=17) (qs:=[2,2,2,3,3,3,3,3,17])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p17,True.intro⟩ (by decide +kernel)

theorem p33053 : Nat.Prime 33053 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8263])
    ⟨p2,p2,p8263,True.intro⟩ (by decide +kernel)

theorem p33083 : Nat.Prime 33083 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,17,139])
    ⟨p2,p7,p17,p139,True.intro⟩ (by decide +kernel)

theorem p33107 : Nat.Prime 33107 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,16553])
    ⟨p2,p16553,True.intro⟩ (by decide +kernel)

theorem p33119 : Nat.Prime 33119 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,29,571])
    ⟨p2,p29,p571,True.intro⟩ (by decide +kernel)

theorem p33149 : Nat.Prime 33149 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8287])
    ⟨p2,p2,p8287,True.intro⟩ (by decide +kernel)

theorem p33181 : Nat.Prime 33181 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,5,7,79])
    ⟨p2,p2,p3,p5,p7,p79,True.intro⟩ (by decide +kernel)

theorem p33191 : Nat.Prime 33191 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,3319])
    ⟨p2,p5,p3319,True.intro⟩ (by decide +kernel)

theorem p33223 : Nat.Prime 33223 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,3,7,7,113])
    ⟨p2,p3,p7,p7,p113,True.intro⟩ (by decide +kernel)

theorem p33247 : Nat.Prime 33247 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,1847])
    ⟨p2,p3,p3,p1847,True.intro⟩ (by decide +kernel)

theorem p33311 : Nat.Prime 33311 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,3331])
    ⟨p2,p5,p3331,True.intro⟩ (by decide +kernel)

theorem p33317 : Nat.Prime 33317 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8329])
    ⟨p2,p2,p8329,True.intro⟩ (by decide +kernel)

theorem p33329 : Nat.Prime 33329 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2083])
    ⟨p2,p2,p2,p2,p2083,True.intro⟩ (by decide +kernel)

theorem p33331 : Nat.Prime 33331 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,11,101])
    ⟨p2,p3,p5,p11,p101,True.intro⟩ (by decide +kernel)

theorem p33343 : Nat.Prime 33343 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5557])
    ⟨p2,p3,p5557,True.intro⟩ (by decide +kernel)

theorem p33349 : Nat.Prime 33349 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,7,397])
    ⟨p2,p2,p3,p7,p397,True.intro⟩ (by decide +kernel)

theorem p33359 : Nat.Prime 33359 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,13,1283])
    ⟨p2,p13,p1283,True.intro⟩ (by decide +kernel)

theorem p33391 : Nat.Prime 33391 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,5,7,53])
    ⟨p2,p3,p3,p5,p7,p53,True.intro⟩ (by decide +kernel)

theorem p33409 : Nat.Prime 33409 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,2,2,3,3,29])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p29,True.intro⟩ (by decide +kernel)

theorem p33413 : Nat.Prime 33413 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8353])
    ⟨p2,p2,p8353,True.intro⟩ (by decide +kernel)

theorem p33427 : Nat.Prime 33427 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,619])
    ⟨p2,p3,p3,p3,p619,True.intro⟩ (by decide +kernel)

theorem p33457 : Nat.Prime 33457 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,3,17,41])
    ⟨p2,p2,p2,p2,p3,p17,p41,True.intro⟩ (by decide +kernel)

theorem p33461 : Nat.Prime 33461 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,7,239])
    ⟨p2,p2,p5,p7,p239,True.intro⟩ (by decide +kernel)

theorem p33479 : Nat.Prime 33479 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,19,881])
    ⟨p2,p19,p881,True.intro⟩ (by decide +kernel)

theorem p33487 : Nat.Prime 33487 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,5581])
    ⟨p2,p3,p5581,True.intro⟩ (by decide +kernel)

theorem p33521 : Nat.Prime 33521 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,2,2,5,419])
    ⟨p2,p2,p2,p2,p5,p419,True.intro⟩ (by decide +kernel)

theorem p33529 : Nat.Prime 33529 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,11,127])
    ⟨p2,p2,p2,p3,p11,p127,True.intro⟩ (by decide +kernel)

theorem p33577 : Nat.Prime 33577 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1399])
    ⟨p2,p2,p2,p3,p1399,True.intro⟩ (by decide +kernel)

theorem p33587 : Nat.Prime 33587 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,7,2399])
    ⟨p2,p7,p2399,True.intro⟩ (by decide +kernel)

theorem p33617 : Nat.Prime 33617 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,11,191])
    ⟨p2,p2,p2,p2,p11,p191,True.intro⟩ (by decide +kernel)

theorem p33629 : Nat.Prime 33629 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,1201])
    ⟨p2,p2,p7,p1201,True.intro⟩ (by decide +kernel)

theorem p33637 : Nat.Prime 33637 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,2803])
    ⟨p2,p2,p3,p2803,True.intro⟩ (by decide +kernel)

theorem p33679 : Nat.Prime 33679 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,1871])
    ⟨p2,p3,p3,p1871,True.intro⟩ (by decide +kernel)

theorem p33721 : Nat.Prime 33721 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,3,5,281])
    ⟨p2,p2,p2,p3,p5,p281,True.intro⟩ (by decide +kernel)

theorem p33767 : Nat.Prime 33767 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,16883])
    ⟨p2,p16883,True.intro⟩ (by decide +kernel)

theorem p33773 : Nat.Prime 33773 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8443])
    ⟨p2,p2,p8443,True.intro⟩ (by decide +kernel)

theorem p33791 : Nat.Prime 33791 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,31,109])
    ⟨p2,p5,p31,p109,True.intro⟩ (by decide +kernel)

theorem p33809 : Nat.Prime 33809 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2113])
    ⟨p2,p2,p2,p2,p2113,True.intro⟩ (by decide +kernel)

theorem p33811 : Nat.Prime 33811 :=
  prime_packet (g:=15) (width:=17) (qs:=[2,3,5,7,7,23])
    ⟨p2,p3,p5,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p33851 : Nat.Prime 33851 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,677])
    ⟨p2,p5,p5,p677,True.intro⟩ (by decide +kernel)

theorem p33857 : Nat.Prime 33857 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,23,23])
    ⟨p2,p2,p2,p2,p2,p2,p23,p23,True.intro⟩ (by decide +kernel)

theorem p33863 : Nat.Prime 33863 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,16931])
    ⟨p2,p16931,True.intro⟩ (by decide +kernel)

theorem p33937 : Nat.Prime 33937 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,3,7,101])
    ⟨p2,p2,p2,p2,p3,p7,p101,True.intro⟩ (by decide +kernel)

theorem p33941 : Nat.Prime 33941 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,1697])
    ⟨p2,p2,p5,p1697,True.intro⟩ (by decide +kernel)

theorem p33997 : Nat.Prime 33997 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,2833])
    ⟨p2,p2,p3,p2833,True.intro⟩ (by decide +kernel)

theorem p34031 : Nat.Prime 34031 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,41,83])
    ⟨p2,p5,p41,p83,True.intro⟩ (by decide +kernel)

theorem p34033 : Nat.Prime 34033 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,3,709])
    ⟨p2,p2,p2,p2,p3,p709,True.intro⟩ (by decide +kernel)

theorem p34123 : Nat.Prime 34123 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,11,11,47])
    ⟨p2,p3,p11,p11,p47,True.intro⟩ (by decide +kernel)

theorem p34183 : Nat.Prime 34183 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,3,211])
    ⟨p2,p3,p3,p3,p3,p211,True.intro⟩ (by decide +kernel)

theorem p34213 : Nat.Prime 34213 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,2851])
    ⟨p2,p2,p3,p2851,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

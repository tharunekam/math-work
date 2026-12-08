import AllSquareTriples
import TripleFullP000
import TripleFullP010
import TripleFullP006
import TripleFullP002
import TripleFullP001
import TripleFullP004
import TripleFullP018
import TripleFullP007
import TripleFullP003
import TripleFullP011
import TripleFullP005
import TripleFullP019
import TripleFullP008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p34253 : Nat.Prime 34253 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8563])
    ⟨p2,p2,p8563,True.intro⟩ (by decide +kernel)

theorem p34273 : Nat.Prime 34273 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,3,3,7,17])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p17,True.intro⟩ (by decide +kernel)

theorem p34283 : Nat.Prime 34283 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,61,281])
    ⟨p2,p61,p281,True.intro⟩ (by decide +kernel)

theorem p34313 : Nat.Prime 34313 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,4289])
    ⟨p2,p2,p2,p4289,True.intro⟩ (by decide +kernel)

theorem p34469 : Nat.Prime 34469 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,7,1231])
    ⟨p2,p2,p7,p1231,True.intro⟩ (by decide +kernel)

theorem p34487 : Nat.Prime 34487 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,43,401])
    ⟨p2,p43,p401,True.intro⟩ (by decide +kernel)

theorem p34499 : Nat.Prime 34499 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,47,367])
    ⟨p2,p47,p367,True.intro⟩ (by decide +kernel)

theorem p34501 : Nat.Prime 34501 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,3,5,5,5,23])
    ⟨p2,p2,p3,p5,p5,p5,p23,True.intro⟩ (by decide +kernel)

theorem p34513 : Nat.Prime 34513 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,719])
    ⟨p2,p2,p2,p2,p3,p719,True.intro⟩ (by decide +kernel)

theorem p34519 : Nat.Prime 34519 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,523])
    ⟨p2,p3,p11,p523,True.intro⟩ (by decide +kernel)

theorem p34537 : Nat.Prime 34537 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1439])
    ⟨p2,p2,p2,p3,p1439,True.intro⟩ (by decide +kernel)

theorem p34543 : Nat.Prime 34543 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,19,101])
    ⟨p2,p3,p3,p19,p101,True.intro⟩ (by decide +kernel)

theorem p34549 : Nat.Prime 34549 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,2879])
    ⟨p2,p2,p3,p2879,True.intro⟩ (by decide +kernel)

theorem p34583 : Nat.Prime 34583 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,17291])
    ⟨p2,p17291,True.intro⟩ (by decide +kernel)

theorem p34589 : Nat.Prime 34589 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8647])
    ⟨p2,p2,p8647,True.intro⟩ (by decide +kernel)

theorem p34649 : Nat.Prime 34649 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,61,71])
    ⟨p2,p2,p2,p61,p71,True.intro⟩ (by decide +kernel)

theorem p34673 : Nat.Prime 34673 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,11,197])
    ⟨p2,p2,p2,p2,p11,p197,True.intro⟩ (by decide +kernel)

theorem p34687 : Nat.Prime 34687 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,41,47])
    ⟨p2,p3,p3,p41,p47,True.intro⟩ (by decide +kernel)

theorem p34693 : Nat.Prime 34693 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,7,7,59])
    ⟨p2,p2,p3,p7,p7,p59,True.intro⟩ (by decide +kernel)

theorem p34747 : Nat.Prime 34747 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5791])
    ⟨p2,p3,p5791,True.intro⟩ (by decide +kernel)

theorem p34759 : Nat.Prime 34759 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,1931])
    ⟨p2,p3,p3,p1931,True.intro⟩ (by decide +kernel)

theorem p34781 : Nat.Prime 34781 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,37,47])
    ⟨p2,p2,p5,p37,p47,True.intro⟩ (by decide +kernel)

theorem p34807 : Nat.Prime 34807 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5801])
    ⟨p2,p3,p5801,True.intro⟩ (by decide +kernel)

theorem p34819 : Nat.Prime 34819 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,829])
    ⟨p2,p3,p7,p829,True.intro⟩ (by decide +kernel)

theorem p34843 : Nat.Prime 34843 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5807])
    ⟨p2,p3,p5807,True.intro⟩ (by decide +kernel)

theorem p34849 : Nat.Prime 34849 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,3,3,11,11])
    ⟨p2,p2,p2,p2,p2,p3,p3,p11,p11,True.intro⟩ (by decide +kernel)

theorem p34877 : Nat.Prime 34877 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8719])
    ⟨p2,p2,p8719,True.intro⟩ (by decide +kernel)

theorem p34883 : Nat.Prime 34883 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,107,163])
    ⟨p2,p107,p163,True.intro⟩ (by decide +kernel)

theorem p34949 : Nat.Prime 34949 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8737])
    ⟨p2,p2,p8737,True.intro⟩ (by decide +kernel)

theorem p34963 : Nat.Prime 34963 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5827])
    ⟨p2,p3,p5827,True.intro⟩ (by decide +kernel)

theorem p34981 : Nat.Prime 34981 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,11,53])
    ⟨p2,p2,p3,p5,p11,p53,True.intro⟩ (by decide +kernel)

theorem p35023 : Nat.Prime 35023 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,13,449])
    ⟨p2,p3,p13,p449,True.intro⟩ (by decide +kernel)

theorem p35027 : Nat.Prime 35027 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,83,211])
    ⟨p2,p83,p211,True.intro⟩ (by decide +kernel)

theorem p35051 : Nat.Prime 35051 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,701])
    ⟨p2,p5,p5,p701,True.intro⟩ (by decide +kernel)

theorem p35069 : Nat.Prime 35069 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,797])
    ⟨p2,p2,p11,p797,True.intro⟩ (by decide +kernel)

theorem p35081 : Nat.Prime 35081 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,877])
    ⟨p2,p2,p2,p5,p877,True.intro⟩ (by decide +kernel)

theorem p35089 : Nat.Prime 35089 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,17,43])
    ⟨p2,p2,p2,p2,p3,p17,p43,True.intro⟩ (by decide +kernel)

theorem p35107 : Nat.Prime 35107 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5851])
    ⟨p2,p3,p5851,True.intro⟩ (by decide +kernel)

theorem p35111 : Nat.Prime 35111 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,5,3511])
    ⟨p2,p5,p3511,True.intro⟩ (by decide +kernel)

theorem p35117 : Nat.Prime 35117 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8779])
    ⟨p2,p2,p8779,True.intro⟩ (by decide +kernel)

theorem p35149 : Nat.Prime 35149 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,29,101])
    ⟨p2,p2,p3,p29,p101,True.intro⟩ (by decide +kernel)

theorem p35153 : Nat.Prime 35153 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,13,13,13])
    ⟨p2,p2,p2,p2,p13,p13,p13,True.intro⟩ (by decide +kernel)

theorem p35159 : Nat.Prime 35159 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,17579])
    ⟨p2,p17579,True.intro⟩ (by decide +kernel)

theorem p35171 : Nat.Prime 35171 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,3517])
    ⟨p2,p5,p3517,True.intro⟩ (by decide +kernel)

theorem p35201 : Nat.Prime 35201 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,5,5,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p11,True.intro⟩ (by decide +kernel)

theorem p35227 : Nat.Prime 35227 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,19,103])
    ⟨p2,p3,p3,p19,p103,True.intro⟩ (by decide +kernel)

theorem p35279 : Nat.Prime 35279 :=
  prime_packet (g:=29) (width:=17) (qs:=[2,31,569])
    ⟨p2,p31,p569,True.intro⟩ (by decide +kernel)

theorem p35291 : Nat.Prime 35291 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,3529])
    ⟨p2,p5,p3529,True.intro⟩ (by decide +kernel)

theorem p35317 : Nat.Prime 35317 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,3,3,109])
    ⟨p2,p2,p3,p3,p3,p3,p109,True.intro⟩ (by decide +kernel)

theorem p35327 : Nat.Prime 35327 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,17,1039])
    ⟨p2,p17,p1039,True.intro⟩ (by decide +kernel)

theorem p35353 : Nat.Prime 35353 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,491])
    ⟨p2,p2,p2,p3,p3,p491,True.intro⟩ (by decide +kernel)

theorem p35363 : Nat.Prime 35363 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,17681])
    ⟨p2,p17681,True.intro⟩ (by decide +kernel)

theorem p35407 : Nat.Prime 35407 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,7,281])
    ⟨p2,p3,p3,p7,p281,True.intro⟩ (by decide +kernel)

theorem p35423 : Nat.Prime 35423 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,89,199])
    ⟨p2,p89,p199,True.intro⟩ (by decide +kernel)

theorem p35447 : Nat.Prime 35447 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,37,479])
    ⟨p2,p37,p479,True.intro⟩ (by decide +kernel)

theorem p35533 : Nat.Prime 35533 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,3,7,47])
    ⟨p2,p2,p3,p3,p3,p7,p47,True.intro⟩ (by decide +kernel)

theorem p35537 : Nat.Prime 35537 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2221])
    ⟨p2,p2,p2,p2,p2221,True.intro⟩ (by decide +kernel)

theorem p35591 : Nat.Prime 35591 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,5,3559])
    ⟨p2,p5,p3559,True.intro⟩ (by decide +kernel)

theorem p35593 : Nat.Prime 35593 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1483])
    ⟨p2,p2,p2,p3,p1483,True.intro⟩ (by decide +kernel)

theorem p35597 : Nat.Prime 35597 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,809])
    ⟨p2,p2,p11,p809,True.intro⟩ (by decide +kernel)

theorem p35617 : Nat.Prime 35617 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,2,3,7,53])
    ⟨p2,p2,p2,p2,p2,p3,p7,p53,True.intro⟩ (by decide +kernel)

theorem p35729 : Nat.Prime 35729 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,7,11,29])
    ⟨p2,p2,p2,p2,p7,p11,p29,True.intro⟩ (by decide +kernel)

theorem p35747 : Nat.Prime 35747 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,61,293])
    ⟨p2,p61,p293,True.intro⟩ (by decide +kernel)

theorem p35753 : Nat.Prime 35753 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,41,109])
    ⟨p2,p2,p2,p41,p109,True.intro⟩ (by decide +kernel)

theorem p35759 : Nat.Prime 35759 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,19,941])
    ⟨p2,p19,p941,True.intro⟩ (by decide +kernel)

theorem p35771 : Nat.Prime 35771 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,7,7,73])
    ⟨p2,p5,p7,p7,p73,True.intro⟩ (by decide +kernel)

theorem p35831 : Nat.Prime 35831 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,3583])
    ⟨p2,p5,p3583,True.intro⟩ (by decide +kernel)

theorem p35837 : Nat.Prime 35837 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,17,17,31])
    ⟨p2,p2,p17,p17,p31,True.intro⟩ (by decide +kernel)

theorem p35863 : Nat.Prime 35863 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,43,139])
    ⟨p2,p3,p43,p139,True.intro⟩ (by decide +kernel)

theorem p35911 : Nat.Prime 35911 :=
  prime_packet (g:=12) (width:=17) (qs:=[2,3,3,3,5,7,19])
    ⟨p2,p3,p3,p3,p5,p7,p19,True.intro⟩ (by decide +kernel)

theorem p35933 : Nat.Prime 35933 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13,691])
    ⟨p2,p2,p13,p691,True.intro⟩ (by decide +kernel)

theorem p35969 : Nat.Prime 35969 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,281])
    ⟨p2,p2,p2,p2,p2,p2,p2,p281,True.intro⟩ (by decide +kernel)

theorem p35977 : Nat.Prime 35977 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,3,1499])
    ⟨p2,p2,p2,p3,p1499,True.intro⟩ (by decide +kernel)

theorem p35999 : Nat.Prime 35999 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,41,439])
    ⟨p2,p41,p439,True.intro⟩ (by decide +kernel)

theorem p36109 : Nat.Prime 36109 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,17,59])
    ⟨p2,p2,p3,p3,p17,p59,True.intro⟩ (by decide +kernel)

theorem p36131 : Nat.Prime 36131 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,3613])
    ⟨p2,p5,p3613,True.intro⟩ (by decide +kernel)

theorem p36151 : Nat.Prime 36151 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,241])
    ⟨p2,p3,p5,p5,p241,True.intro⟩ (by decide +kernel)

theorem p36161 : Nat.Prime 36161 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,5,113])
    ⟨p2,p2,p2,p2,p2,p2,p5,p113,True.intro⟩ (by decide +kernel)

theorem p36187 : Nat.Prime 36187 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,37,163])
    ⟨p2,p3,p37,p163,True.intro⟩ (by decide +kernel)

theorem p36217 : Nat.Prime 36217 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,2,2,3,3,503])
    ⟨p2,p2,p2,p3,p3,p503,True.intro⟩ (by decide +kernel)

theorem p36451 : Nat.Prime 36451 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,3,3,3,3,3,5,5])
    ⟨p2,p3,p3,p3,p3,p3,p3,p5,p5,True.intro⟩ (by decide +kernel)

theorem p36493 : Nat.Prime 36493 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3041])
    ⟨p2,p2,p3,p3041,True.intro⟩ (by decide +kernel)

theorem p36527 : Nat.Prime 36527 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,2609])
    ⟨p2,p7,p2609,True.intro⟩ (by decide +kernel)

theorem p36599 : Nat.Prime 36599 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,29,631])
    ⟨p2,p29,p631,True.intro⟩ (by decide +kernel)

theorem p36629 : Nat.Prime 36629 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,9157])
    ⟨p2,p2,p9157,True.intro⟩ (by decide +kernel)

theorem p36677 : Nat.Prime 36677 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,53,173])
    ⟨p2,p2,p53,p173,True.intro⟩ (by decide +kernel)

theorem p36713 : Nat.Prime 36713 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,13,353])
    ⟨p2,p2,p2,p13,p353,True.intro⟩ (by decide +kernel)

theorem p36809 : Nat.Prime 36809 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,43,107])
    ⟨p2,p2,p2,p43,p107,True.intro⟩ (by decide +kernel)

theorem p36821 : Nat.Prime 36821 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,7,263])
    ⟨p2,p2,p5,p7,p263,True.intro⟩ (by decide +kernel)

theorem p36913 : Nat.Prime 36913 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,3,769])
    ⟨p2,p2,p2,p2,p3,p769,True.intro⟩ (by decide +kernel)

theorem p36923 : Nat.Prime 36923 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,18461])
    ⟨p2,p18461,True.intro⟩ (by decide +kernel)

theorem p36943 : Nat.Prime 36943 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,47,131])
    ⟨p2,p3,p47,p131,True.intro⟩ (by decide +kernel)

theorem p36947 : Nat.Prime 36947 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,7,13,29])
    ⟨p2,p7,p7,p13,p29,True.intro⟩ (by decide +kernel)

theorem p36973 : Nat.Prime 36973 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,13,79])
    ⟨p2,p2,p3,p3,p13,p79,True.intro⟩ (by decide +kernel)

theorem p36979 : Nat.Prime 36979 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,6163])
    ⟨p2,p3,p6163,True.intro⟩ (by decide +kernel)

theorem p37003 : Nat.Prime 37003 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,881])
    ⟨p2,p3,p7,p881,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

import AllSquareTriples
import TripleFullP000
import TripleFullP008
import TripleFullP006
import TripleFullP001
import TripleFullP002
import TripleFullP004
import TripleFullP011
import TripleFullP019
import TripleFullP005
import TripleFullP012
import TripleFullP003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p37039 : Nat.Prime 37039 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,6173])
    ⟨p2,p3,p6173,True.intro⟩ (by decide +kernel)

theorem p37061 : Nat.Prime 37061 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,17,109])
    ⟨p2,p2,p5,p17,p109,True.intro⟩ (by decide +kernel)

theorem p37097 : Nat.Prime 37097 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,4637])
    ⟨p2,p2,p2,p4637,True.intro⟩ (by decide +kernel)

theorem p37117 : Nat.Prime 37117 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1031])
    ⟨p2,p2,p3,p3,p1031,True.intro⟩ (by decide +kernel)

theorem p37139 : Nat.Prime 37139 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,31,599])
    ⟨p2,p31,p599,True.intro⟩ (by decide +kernel)

theorem p37159 : Nat.Prime 37159 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,563])
    ⟨p2,p3,p11,p563,True.intro⟩ (by decide +kernel)

theorem p37217 : Nat.Prime 37217 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,1163])
    ⟨p2,p2,p2,p2,p2,p1163,True.intro⟩ (by decide +kernel)

theorem p37273 : Nat.Prime 37273 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1553])
    ⟨p2,p2,p2,p3,p1553,True.intro⟩ (by decide +kernel)

theorem p37309 : Nat.Prime 37309 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,3,3109])
    ⟨p2,p2,p3,p3109,True.intro⟩ (by decide +kernel)

theorem p37337 : Nat.Prime 37337 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,13,359])
    ⟨p2,p2,p2,p13,p359,True.intro⟩ (by decide +kernel)

theorem p37357 : Nat.Prime 37357 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,11,283])
    ⟨p2,p2,p3,p11,p283,True.intro⟩ (by decide +kernel)

theorem p37379 : Nat.Prime 37379 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,1699])
    ⟨p2,p11,p1699,True.intro⟩ (by decide +kernel)

theorem p37441 : Nat.Prime 37441 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,2,2,2,3,3,5,13])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p13,True.intro⟩ (by decide +kernel)

theorem p37447 : Nat.Prime 37447 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,79,79])
    ⟨p2,p3,p79,p79,True.intro⟩ (by decide +kernel)

theorem p37489 : Nat.Prime 37489 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,2,2,2,3,11,71])
    ⟨p2,p2,p2,p2,p3,p11,p71,True.intro⟩ (by decide +kernel)

theorem p37561 : Nat.Prime 37561 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,3,5,313])
    ⟨p2,p2,p2,p3,p5,p313,True.intro⟩ (by decide +kernel)

theorem p37571 : Nat.Prime 37571 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,13,17,17])
    ⟨p2,p5,p13,p17,p17,True.intro⟩ (by decide +kernel)

theorem p37589 : Nat.Prime 37589 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,9397])
    ⟨p2,p2,p9397,True.intro⟩ (by decide +kernel)

theorem p37591 : Nat.Prime 37591 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,5,7,179])
    ⟨p2,p3,p5,p7,p179,True.intro⟩ (by decide +kernel)

theorem p37619 : Nat.Prime 37619 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,2687])
    ⟨p2,p7,p2687,True.intro⟩ (by decide +kernel)

theorem p37633 : Nat.Prime 37633 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,2,2,3,7,7])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p7,p7,True.intro⟩ (by decide +kernel)

theorem p37649 : Nat.Prime 37649 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,13,181])
    ⟨p2,p2,p2,p2,p13,p181,True.intro⟩ (by decide +kernel)

theorem p37657 : Nat.Prime 37657 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,523])
    ⟨p2,p2,p2,p3,p3,p523,True.intro⟩ (by decide +kernel)

theorem p37699 : Nat.Prime 37699 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,61,103])
    ⟨p2,p3,p61,p103,True.intro⟩ (by decide +kernel)

theorem p37717 : Nat.Prime 37717 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,7,449])
    ⟨p2,p2,p3,p7,p449,True.intro⟩ (by decide +kernel)

theorem p37799 : Nat.Prime 37799 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,18899])
    ⟨p2,p18899,True.intro⟩ (by decide +kernel)

theorem p37811 : Nat.Prime 37811 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,19,199])
    ⟨p2,p5,p19,p199,True.intro⟩ (by decide +kernel)

theorem p37879 : Nat.Prime 37879 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,59,107])
    ⟨p2,p3,p59,p107,True.intro⟩ (by decide +kernel)

theorem p38011 : Nat.Prime 38011 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,7,181])
    ⟨p2,p3,p5,p7,p181,True.intro⟩ (by decide +kernel)

theorem p38039 : Nat.Prime 38039 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,11,13,19])
    ⟨p2,p7,p11,p13,p19,True.intro⟩ (by decide +kernel)

theorem p38053 : Nat.Prime 38053 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,7,151])
    ⟨p2,p2,p3,p3,p7,p151,True.intro⟩ (by decide +kernel)

theorem p38083 : Nat.Prime 38083 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,577])
    ⟨p2,p3,p11,p577,True.intro⟩ (by decide +kernel)

theorem p38113 : Nat.Prime 38113 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,3,397])
    ⟨p2,p2,p2,p2,p2,p3,p397,True.intro⟩ (by decide +kernel)

theorem p38153 : Nat.Prime 38153 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,19,251])
    ⟨p2,p2,p2,p19,p251,True.intro⟩ (by decide +kernel)

theorem p38183 : Nat.Prime 38183 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,17,1123])
    ⟨p2,p17,p1123,True.intro⟩ (by decide +kernel)

theorem p38201 : Nat.Prime 38201 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,5,191])
    ⟨p2,p2,p2,p5,p5,p191,True.intro⟩ (by decide +kernel)

theorem p38219 : Nat.Prime 38219 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,97,197])
    ⟨p2,p97,p197,True.intro⟩ (by decide +kernel)

theorem p38281 : Nat.Prime 38281 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,2,3,5,11,29])
    ⟨p2,p2,p2,p3,p5,p11,p29,True.intro⟩ (by decide +kernel)

theorem p38287 : Nat.Prime 38287 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,3,3,709])
    ⟨p2,p3,p3,p3,p709,True.intro⟩ (by decide +kernel)

theorem p38299 : Nat.Prime 38299 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,13,491])
    ⟨p2,p3,p13,p491,True.intro⟩ (by decide +kernel)

theorem p38303 : Nat.Prime 38303 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,1741])
    ⟨p2,p11,p1741,True.intro⟩ (by decide +kernel)

theorem p38377 : Nat.Prime 38377 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,13,41])
    ⟨p2,p2,p2,p3,p3,p13,p41,True.intro⟩ (by decide +kernel)

theorem p38393 : Nat.Prime 38393 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,4799])
    ⟨p2,p2,p2,p4799,True.intro⟩ (by decide +kernel)

theorem p38449 : Nat.Prime 38449 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,2,3,3,3,89])
    ⟨p2,p2,p2,p2,p3,p3,p3,p89,True.intro⟩ (by decide +kernel)

theorem p38501 : Nat.Prime 38501 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,5,5,7,11])
    ⟨p2,p2,p5,p5,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p38593 : Nat.Prime 38593 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,3,3,67])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p67,True.intro⟩ (by decide +kernel)

theorem p38603 : Nat.Prime 38603 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19301])
    ⟨p2,p19301,True.intro⟩ (by decide +kernel)

theorem p38609 : Nat.Prime 38609 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,19,127])
    ⟨p2,p2,p2,p2,p19,p127,True.intro⟩ (by decide +kernel)

theorem p38629 : Nat.Prime 38629 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,29,37])
    ⟨p2,p2,p3,p3,p29,p37,True.intro⟩ (by decide +kernel)

theorem p38639 : Nat.Prime 38639 :=
  prime_packet (g:=29) (width:=17) (qs:=[2,19319])
    ⟨p2,p19319,True.intro⟩ (by decide +kernel)

theorem p38669 : Nat.Prime 38669 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,1381])
    ⟨p2,p2,p7,p1381,True.intro⟩ (by decide +kernel)

theorem p38677 : Nat.Prime 38677 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,11,293])
    ⟨p2,p2,p3,p11,p293,True.intro⟩ (by decide +kernel)

theorem p38711 : Nat.Prime 38711 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,7,7,79])
    ⟨p2,p5,p7,p7,p79,True.intro⟩ (by decide +kernel)

theorem p38723 : Nat.Prime 38723 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19,1019])
    ⟨p2,p19,p1019,True.intro⟩ (by decide +kernel)

theorem p38729 : Nat.Prime 38729 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,47,103])
    ⟨p2,p2,p2,p47,p103,True.intro⟩ (by decide +kernel)

theorem p38737 : Nat.Prime 38737 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,3,3,269])
    ⟨p2,p2,p2,p2,p3,p3,p269,True.intro⟩ (by decide +kernel)

theorem p38851 : Nat.Prime 38851 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,7,37])
    ⟨p2,p3,p5,p5,p7,p37,True.intro⟩ (by decide +kernel)

theorem p38891 : Nat.Prime 38891 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,3889])
    ⟨p2,p5,p3889,True.intro⟩ (by decide +kernel)

theorem p38933 : Nat.Prime 38933 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,9733])
    ⟨p2,p2,p9733,True.intro⟩ (by decide +kernel)

theorem p38953 : Nat.Prime 38953 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,541])
    ⟨p2,p2,p2,p3,p3,p541,True.intro⟩ (by decide +kernel)

theorem p38971 : Nat.Prime 38971 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,5,433])
    ⟨p2,p3,p3,p5,p433,True.intro⟩ (by decide +kernel)

theorem p39019 : Nat.Prime 39019 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,929])
    ⟨p2,p3,p7,p929,True.intro⟩ (by decide +kernel)

theorem p39043 : Nat.Prime 39043 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,3,241])
    ⟨p2,p3,p3,p3,p3,p241,True.intro⟩ (by decide +kernel)

theorem p39079 : Nat.Prime 39079 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,13,167])
    ⟨p2,p3,p3,p13,p167,True.intro⟩ (by decide +kernel)

theorem p39103 : Nat.Prime 39103 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,7,7,7,19])
    ⟨p2,p3,p7,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p39133 : Nat.Prime 39133 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,1087])
    ⟨p2,p2,p3,p3,p1087,True.intro⟩ (by decide +kernel)

theorem p39161 : Nat.Prime 39161 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,11,89])
    ⟨p2,p2,p2,p5,p11,p89,True.intro⟩ (by decide +kernel)

theorem p39191 : Nat.Prime 39191 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,3919])
    ⟨p2,p5,p3919,True.intro⟩ (by decide +kernel)

theorem p39199 : Nat.Prime 39199 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,3,47,139])
    ⟨p2,p3,p47,p139,True.intro⟩ (by decide +kernel)

theorem p39233 : Nat.Prime 39233 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,613])
    ⟨p2,p2,p2,p2,p2,p2,p613,True.intro⟩ (by decide +kernel)

theorem p39239 : Nat.Prime 39239 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,23,853])
    ⟨p2,p23,p853,True.intro⟩ (by decide +kernel)

theorem p39301 : Nat.Prime 39301 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,3,5,5,131])
    ⟨p2,p2,p3,p5,p5,p131,True.intro⟩ (by decide +kernel)

theorem p39313 : Nat.Prime 39313 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,3,3,3,7,13])
    ⟨p2,p2,p2,p2,p3,p3,p3,p7,p13,True.intro⟩ (by decide +kernel)

theorem p39323 : Nat.Prime 39323 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19661])
    ⟨p2,p19661,True.intro⟩ (by decide +kernel)

theorem p39343 : Nat.Prime 39343 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,79,83])
    ⟨p2,p3,p79,p83,True.intro⟩ (by decide +kernel)

theorem p39383 : Nat.Prime 39383 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,29,97])
    ⟨p2,p7,p29,p97,True.intro⟩ (by decide +kernel)

theorem p39419 : Nat.Prime 39419 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19709])
    ⟨p2,p19709,True.intro⟩ (by decide +kernel)

theorem p39443 : Nat.Prime 39443 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,13,37,41])
    ⟨p2,p13,p37,p41,True.intro⟩ (by decide +kernel)

theorem p39503 : Nat.Prime 39503 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,19751])
    ⟨p2,p19751,True.intro⟩ (by decide +kernel)

theorem p39541 : Nat.Prime 39541 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,659])
    ⟨p2,p2,p3,p5,p659,True.intro⟩ (by decide +kernel)

theorem p39569 : Nat.Prime 39569 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2473])
    ⟨p2,p2,p2,p2,p2473,True.intro⟩ (by decide +kernel)

theorem p39581 : Nat.Prime 39581 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,1979])
    ⟨p2,p2,p5,p1979,True.intro⟩ (by decide +kernel)

theorem p39607 : Nat.Prime 39607 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,23,41])
    ⟨p2,p3,p7,p23,p41,True.intro⟩ (by decide +kernel)

theorem p39619 : Nat.Prime 39619 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,31,71])
    ⟨p2,p3,p3,p31,p71,True.intro⟩ (by decide +kernel)

theorem p39623 : Nat.Prime 39623 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,1801])
    ⟨p2,p11,p1801,True.intro⟩ (by decide +kernel)

theorem p39631 : Nat.Prime 39631 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,1321])
    ⟨p2,p3,p5,p1321,True.intro⟩ (by decide +kernel)

theorem p39659 : Nat.Prime 39659 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,79,251])
    ⟨p2,p79,p251,True.intro⟩ (by decide +kernel)

theorem p39667 : Nat.Prime 39667 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,601])
    ⟨p2,p3,p11,p601,True.intro⟩ (by decide +kernel)

theorem p39703 : Nat.Prime 39703 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,13,509])
    ⟨p2,p3,p13,p509,True.intro⟩ (by decide +kernel)

theorem p39719 : Nat.Prime 39719 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,2837])
    ⟨p2,p7,p2837,True.intro⟩ (by decide +kernel)

theorem p39733 : Nat.Prime 39733 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,7,11,43])
    ⟨p2,p2,p3,p7,p11,p43,True.intro⟩ (by decide +kernel)

theorem p39749 : Nat.Prime 39749 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,523])
    ⟨p2,p2,p19,p523,True.intro⟩ (by decide +kernel)

theorem p39769 : Nat.Prime 39769 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,3,1657])
    ⟨p2,p2,p2,p3,p1657,True.intro⟩ (by decide +kernel)

theorem p39779 : Nat.Prime 39779 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19889])
    ⟨p2,p19889,True.intro⟩ (by decide +kernel)

theorem p39791 : Nat.Prime 39791 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,23,173])
    ⟨p2,p5,p23,p173,True.intro⟩ (by decide +kernel)

theorem p39799 : Nat.Prime 39799 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,11,67])
    ⟨p2,p3,p3,p3,p11,p67,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

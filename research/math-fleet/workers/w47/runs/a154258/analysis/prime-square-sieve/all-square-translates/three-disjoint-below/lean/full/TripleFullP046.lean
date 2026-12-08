import AllSquareTriples
import TripleFullP000
import TripleFullP005
import TripleFullP002
import TripleFullP027
import TripleFullP010
import TripleFullP022
import TripleFullP001
import TripleFullP036
import TripleFullP006
import TripleFullP003
import TripleFullP004
import TripleFullP016
import TripleFullP012
import TripleFullP018
import TripleFullP037
import TripleFullP014
import TripleFullP028
import TripleFullP007
import TripleFullP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p142019 : Nat.Prime 142019 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,17,4177])
    ⟨p2,p17,p4177,True.intro⟩ (by decide +kernel)

theorem p142223 : Nat.Prime 142223 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,17,47,89])
    ⟨p2,p17,p47,p89,True.intro⟩ (by decide +kernel)

theorem p142453 : Nat.Prime 142453 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,1319])
    ⟨p2,p2,p3,p3,p3,p1319,True.intro⟩ (by decide +kernel)

theorem p142469 : Nat.Prime 142469 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,35617])
    ⟨p2,p2,p35617,True.intro⟩ (by decide +kernel)

theorem p142699 : Nat.Prime 142699 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,17,1399])
    ⟨p2,p3,p17,p1399,True.intro⟩ (by decide +kernel)

theorem p142759 : Nat.Prime 142759 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,3,7,11,103])
    ⟨p2,p3,p3,p7,p11,p103,True.intro⟩ (by decide +kernel)

theorem p142867 : Nat.Prime 142867 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,7937])
    ⟨p2,p3,p3,p7937,True.intro⟩ (by decide +kernel)

theorem p143063 : Nat.Prime 143063 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,233,307])
    ⟨p2,p233,p307,True.intro⟩ (by decide +kernel)

theorem p143239 : Nat.Prime 143239 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,23873])
    ⟨p2,p3,p23873,True.intro⟩ (by decide +kernel)

theorem p143609 : Nat.Prime 143609 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,29,619])
    ⟨p2,p2,p2,p29,p619,True.intro⟩ (by decide +kernel)

theorem p143699 : Nat.Prime 143699 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,71849])
    ⟨p2,p71849,True.intro⟩ (by decide +kernel)

theorem p143779 : Nat.Prime 143779 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,31,773])
    ⟨p2,p3,p31,p773,True.intro⟩ (by decide +kernel)

theorem p143821 : Nat.Prime 143821 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,5,17,47])
    ⟨p2,p2,p3,p3,p5,p17,p47,True.intro⟩ (by decide +kernel)

theorem p144031 : Nat.Prime 144031 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,5,4801])
    ⟨p2,p3,p5,p4801,True.intro⟩ (by decide +kernel)

theorem p144349 : Nat.Prime 144349 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,3,23,523])
    ⟨p2,p2,p3,p23,p523,True.intro⟩ (by decide +kernel)

theorem p144409 : Nat.Prime 144409 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,2,2,3,11,547])
    ⟨p2,p2,p2,p3,p11,p547,True.intro⟩ (by decide +kernel)

theorem p144479 : Nat.Prime 144479 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,29,47,53])
    ⟨p2,p29,p47,p53,True.intro⟩ (by decide +kernel)

theorem p144773 : Nat.Prime 144773 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,17,2129])
    ⟨p2,p2,p17,p2129,True.intro⟩ (by decide +kernel)

theorem p144779 : Nat.Prime 144779 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,191,379])
    ⟨p2,p191,p379,True.intro⟩ (by decide +kernel)

theorem p145063 : Nat.Prime 145063 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,8059])
    ⟨p2,p3,p3,p8059,True.intro⟩ (by decide +kernel)

theorem p145121 : Nat.Prime 145121 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,5,907])
    ⟨p2,p2,p2,p2,p2,p5,p907,True.intro⟩ (by decide +kernel)

theorem p145133 : Nat.Prime 145133 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,13,2791])
    ⟨p2,p2,p13,p2791,True.intro⟩ (by decide +kernel)

theorem p145139 : Nat.Prime 145139 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,7,7,1481])
    ⟨p2,p7,p7,p1481,True.intro⟩ (by decide +kernel)

theorem p145307 : Nat.Prime 145307 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,97,107])
    ⟨p2,p7,p97,p107,True.intro⟩ (by decide +kernel)

theorem p145423 : Nat.Prime 145423 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,2693])
    ⟨p2,p3,p3,p3,p2693,True.intro⟩ (by decide +kernel)

theorem p145513 : Nat.Prime 145513 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,43,47])
    ⟨p2,p2,p2,p3,p3,p43,p47,True.intro⟩ (by decide +kernel)

theorem p145531 : Nat.Prime 145531 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,3,3,5,7,7,11])
    ⟨p2,p3,p3,p3,p5,p7,p7,p11,True.intro⟩ (by decide +kernel)

theorem p145807 : Nat.Prime 145807 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,19,1279])
    ⟨p2,p3,p19,p1279,True.intro⟩ (by decide +kernel)

theorem p145931 : Nat.Prime 145931 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,14593])
    ⟨p2,p5,p14593,True.intro⟩ (by decide +kernel)

theorem p145949 : Nat.Prime 145949 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,31,107])
    ⟨p2,p2,p11,p31,p107,True.intro⟩ (by decide +kernel)

theorem p146063 : Nat.Prime 146063 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,10433])
    ⟨p2,p7,p10433,True.intro⟩ (by decide +kernel)

theorem p146297 : Nat.Prime 146297 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,18287])
    ⟨p2,p2,p2,p18287,True.intro⟩ (by decide +kernel)

theorem p146449 : Nat.Prime 146449 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,2,3,3,3,3,113])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p113,True.intro⟩ (by decide +kernel)

theorem p146521 : Nat.Prime 146521 :=
  prime_packet (g:=23) (width:=19) (qs:=[2,2,2,3,3,5,11,37])
    ⟨p2,p2,p2,p3,p3,p5,p11,p37,True.intro⟩ (by decide +kernel)

theorem p146801 : Nat.Prime 146801 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,5,5,367])
    ⟨p2,p2,p2,p2,p5,p5,p367,True.intro⟩ (by decide +kernel)

theorem p147097 : Nat.Prime 147097 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,3,3,227])
    ⟨p2,p2,p2,p3,p3,p3,p3,p227,True.intro⟩ (by decide +kernel)

theorem p147139 : Nat.Prime 147139 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,137,179])
    ⟨p2,p3,p137,p179,True.intro⟩ (by decide +kernel)

theorem p147353 : Nat.Prime 147353 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,113,163])
    ⟨p2,p2,p2,p113,p163,True.intro⟩ (by decide +kernel)

theorem p147419 : Nat.Prime 147419 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,73709])
    ⟨p2,p73709,True.intro⟩ (by decide +kernel)

theorem p147457 : Nat.Prime 147457 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,True.intro⟩ (by decide +kernel)

theorem p147487 : Nat.Prime 147487 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,47,523])
    ⟨p2,p3,p47,p523,True.intro⟩ (by decide +kernel)

theorem p148013 : Nat.Prime 148013 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,37003])
    ⟨p2,p2,p37003,True.intro⟩ (by decide +kernel)

theorem p148091 : Nat.Prime 148091 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,59,251])
    ⟨p2,p5,p59,p251,True.intro⟩ (by decide +kernel)

theorem p148139 : Nat.Prime 148139 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,17,4357])
    ⟨p2,p17,p4357,True.intro⟩ (by decide +kernel)

theorem p148301 : Nat.Prime 148301 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,1483])
    ⟨p2,p2,p5,p5,p1483,True.intro⟩ (by decide +kernel)

theorem p148303 : Nat.Prime 148303 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,7,11,107])
    ⟨p2,p3,p3,p7,p11,p107,True.intro⟩ (by decide +kernel)

theorem p148411 : Nat.Prime 148411 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,5,17,97])
    ⟨p2,p3,p3,p5,p17,p97,True.intro⟩ (by decide +kernel)

theorem p148457 : Nat.Prime 148457 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,11,241])
    ⟨p2,p2,p2,p7,p11,p241,True.intro⟩ (by decide +kernel)

theorem p148513 : Nat.Prime 148513 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,3,7,13,17])
    ⟨p2,p2,p2,p2,p2,p3,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p148633 : Nat.Prime 148633 :=
  prime_packet (g:=15) (width:=19) (qs:=[2,2,2,3,11,563])
    ⟨p2,p2,p2,p3,p11,p563,True.intro⟩ (by decide +kernel)

theorem p148693 : Nat.Prime 148693 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,12391])
    ⟨p2,p2,p3,p12391,True.intro⟩ (by decide +kernel)

theorem p148817 : Nat.Prime 148817 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,71,131])
    ⟨p2,p2,p2,p2,p71,p131,True.intro⟩ (by decide +kernel)

theorem p148853 : Nat.Prime 148853 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,17,199])
    ⟨p2,p2,p11,p17,p199,True.intro⟩ (by decide +kernel)

theorem p148927 : Nat.Prime 148927 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,24821])
    ⟨p2,p3,p24821,True.intro⟩ (by decide +kernel)

theorem p149033 : Nat.Prime 149033 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,13,1433])
    ⟨p2,p2,p2,p13,p1433,True.intro⟩ (by decide +kernel)

theorem p149309 : Nat.Prime 149309 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,163,229])
    ⟨p2,p2,p163,p229,True.intro⟩ (by decide +kernel)

theorem p149371 : Nat.Prime 149371 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,13,383])
    ⟨p2,p3,p5,p13,p383,True.intro⟩ (by decide +kernel)

theorem p149377 : Nat.Prime 149377 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,2,2,3,389])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p389,True.intro⟩ (by decide +kernel)

theorem p149399 : Nat.Prime 149399 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,74699])
    ⟨p2,p74699,True.intro⟩ (by decide +kernel)

theorem p149543 : Nat.Prime 149543 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,74771])
    ⟨p2,p74771,True.intro⟩ (by decide +kernel)

theorem p150083 : Nat.Prime 150083 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,75041])
    ⟨p2,p75041,True.intro⟩ (by decide +kernel)

theorem p150209 : Nat.Prime 150209 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2347])
    ⟨p2,p2,p2,p2,p2,p2,p2347,True.intro⟩ (by decide +kernel)

theorem p150221 : Nat.Prime 150221 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,5,7,29,37])
    ⟨p2,p2,p5,p7,p29,p37,True.intro⟩ (by decide +kernel)

theorem p150659 : Nat.Prime 150659 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,75329])
    ⟨p2,p75329,True.intro⟩ (by decide +kernel)

theorem p150797 : Nat.Prime 150797 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,37699])
    ⟨p2,p2,p37699,True.intro⟩ (by decide +kernel)

theorem p150827 : Nat.Prime 150827 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,5801])
    ⟨p2,p13,p5801,True.intro⟩ (by decide +kernel)

theorem p151141 : Nat.Prime 151141 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,11,229])
    ⟨p2,p2,p3,p5,p11,p229,True.intro⟩ (by decide +kernel)

theorem p151241 : Nat.Prime 151241 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,5,19,199])
    ⟨p2,p2,p2,p5,p19,p199,True.intro⟩ (by decide +kernel)

theorem p151433 : Nat.Prime 151433 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,23,823])
    ⟨p2,p2,p2,p23,p823,True.intro⟩ (by decide +kernel)

theorem p151553 : Nat.Prime 151553 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,37])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p37,True.intro⟩ (by decide +kernel)

theorem p151667 : Nat.Prime 151667 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,75833])
    ⟨p2,p75833,True.intro⟩ (by decide +kernel)

theorem p151817 : Nat.Prime 151817 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,7,2711])
    ⟨p2,p2,p2,p7,p2711,True.intro⟩ (by decide +kernel)

theorem p151841 : Nat.Prime 151841 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,5,13,73])
    ⟨p2,p2,p2,p2,p2,p5,p13,p73,True.intro⟩ (by decide +kernel)

theorem p151969 : Nat.Prime 151969 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,1583])
    ⟨p2,p2,p2,p2,p2,p3,p1583,True.intro⟩ (by decide +kernel)

theorem p152029 : Nat.Prime 152029 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,41,103])
    ⟨p2,p2,p3,p3,p41,p103,True.intro⟩ (by decide +kernel)

theorem p152093 : Nat.Prime 152093 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,47,809])
    ⟨p2,p2,p47,p809,True.intro⟩ (by decide +kernel)

theorem p152111 : Nat.Prime 152111 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,7,41,53])
    ⟨p2,p5,p7,p41,p53,True.intro⟩ (by decide +kernel)

theorem p152419 : Nat.Prime 152419 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,7,19,191])
    ⟨p2,p3,p7,p19,p191,True.intro⟩ (by decide +kernel)

theorem p152563 : Nat.Prime 152563 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,47,541])
    ⟨p2,p3,p47,p541,True.intro⟩ (by decide +kernel)

theorem p152821 : Nat.Prime 152821 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,5,283])
    ⟨p2,p2,p3,p3,p3,p5,p283,True.intro⟩ (by decide +kernel)

theorem p152897 : Nat.Prime 152897 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2389])
    ⟨p2,p2,p2,p2,p2,p2,p2389,True.intro⟩ (by decide +kernel)

theorem p153071 : Nat.Prime 153071 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,15307])
    ⟨p2,p5,p15307,True.intro⟩ (by decide +kernel)

theorem p153277 : Nat.Prime 153277 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,53,241])
    ⟨p2,p2,p3,p53,p241,True.intro⟩ (by decide +kernel)

theorem p153437 : Nat.Prime 153437 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,89,431])
    ⟨p2,p2,p89,p431,True.intro⟩ (by decide +kernel)

theorem p153457 : Nat.Prime 153457 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,23,139])
    ⟨p2,p2,p2,p2,p3,p23,p139,True.intro⟩ (by decide +kernel)

theorem p153509 : Nat.Prime 153509 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,38377])
    ⟨p2,p2,p38377,True.intro⟩ (by decide +kernel)

theorem p153563 : Nat.Prime 153563 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,76781])
    ⟨p2,p76781,True.intro⟩ (by decide +kernel)

theorem p153689 : Nat.Prime 153689 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,19211])
    ⟨p2,p2,p2,p19211,True.intro⟩ (by decide +kernel)

theorem p153719 : Nat.Prime 153719 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,151,509])
    ⟨p2,p151,p509,True.intro⟩ (by decide +kernel)

theorem p153841 : Nat.Prime 153841 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,2,3,5,641])
    ⟨p2,p2,p2,p2,p3,p5,p641,True.intro⟩ (by decide +kernel)

theorem p154057 : Nat.Prime 154057 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,7,7,131])
    ⟨p2,p2,p2,p3,p7,p7,p131,True.intro⟩ (by decide +kernel)

theorem p154081 : Nat.Prime 154081 :=
  prime_packet (g:=19) (width:=19) (qs:=[2,2,2,2,2,3,3,5,107])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p107,True.intro⟩ (by decide +kernel)

theorem p154157 : Nat.Prime 154157 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,17,2267])
    ⟨p2,p2,p17,p2267,True.intro⟩ (by decide +kernel)

theorem p154267 : Nat.Prime 154267 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,7,3673])
    ⟨p2,p3,p7,p3673,True.intro⟩ (by decide +kernel)

theorem p154321 : Nat.Prime 154321 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,3,5,643])
    ⟨p2,p2,p2,p2,p3,p5,p643,True.intro⟩ (by decide +kernel)

theorem p154753 : Nat.Prime 154753 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,2,2,3,13,31])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p13,p31,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

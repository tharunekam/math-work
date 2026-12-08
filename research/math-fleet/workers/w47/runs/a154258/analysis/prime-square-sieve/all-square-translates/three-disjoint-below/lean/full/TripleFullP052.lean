import AllSquareTriples
import TripleFullP000
import TripleFullP010
import TripleFullP002
import TripleFullP019
import TripleFullP014
import TripleFullP003
import TripleFullP033
import TripleFullP001
import TripleFullP028
import TripleFullP024
import TripleFullP043
import TripleFullP008
import TripleFullP013
import TripleFullP016
import TripleFullP005
import TripleFullP007
import TripleFullP034
import TripleFullP004
import TripleFullP025
import TripleFullP020

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p228601 : Nat.Prime 228601 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,3,3,5,5,127])
    ⟨p2,p2,p2,p3,p3,p5,p5,p127,True.intro⟩ (by decide +kernel)

theorem p228677 : Nat.Prime 228677 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,8167])
    ⟨p2,p2,p7,p8167,True.intro⟩ (by decide +kernel)

theorem p228713 : Nat.Prime 228713 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,11,23,113])
    ⟨p2,p2,p2,p11,p23,p113,True.intro⟩ (by decide +kernel)

theorem p228757 : Nat.Prime 228757 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,11,1733])
    ⟨p2,p2,p3,p11,p1733,True.intro⟩ (by decide +kernel)

theorem p228829 : Nat.Prime 228829 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,19069])
    ⟨p2,p2,p3,p19069,True.intro⟩ (by decide +kernel)

theorem p229027 : Nat.Prime 229027 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,7,7,19,41])
    ⟨p2,p3,p7,p7,p19,p41,True.intro⟩ (by decide +kernel)

theorem p229217 : Nat.Prime 229217 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,13,19,29])
    ⟨p2,p2,p2,p2,p2,p13,p19,p29,True.intro⟩ (by decide +kernel)

theorem p229433 : Nat.Prime 229433 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,17,241])
    ⟨p2,p2,p2,p7,p17,p241,True.intro⟩ (by decide +kernel)

theorem p229627 : Nat.Prime 229627 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,12757])
    ⟨p2,p3,p3,p12757,True.intro⟩ (by decide +kernel)

theorem p229693 : Nat.Prime 229693 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,19141])
    ⟨p2,p2,p3,p19141,True.intro⟩ (by decide +kernel)

theorem p229937 : Nat.Prime 229937 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,7,2053])
    ⟨p2,p2,p2,p2,p7,p2053,True.intro⟩ (by decide +kernel)

theorem p230117 : Nat.Prime 230117 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,57529])
    ⟨p2,p2,p57529,True.intro⟩ (by decide +kernel)

theorem p230273 : Nat.Prime 230273 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,7,257])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p257,True.intro⟩ (by decide +kernel)

theorem p230281 : Nat.Prime 230281 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,3,5,19,101])
    ⟨p2,p2,p2,p3,p5,p19,p101,True.intro⟩ (by decide +kernel)

theorem p230393 : Nat.Prime 230393 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,31,929])
    ⟨p2,p2,p2,p31,p929,True.intro⟩ (by decide +kernel)

theorem p230771 : Nat.Prime 230771 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,47,491])
    ⟨p2,p5,p47,p491,True.intro⟩ (by decide +kernel)

theorem p230833 : Nat.Prime 230833 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,3,7,229])
    ⟨p2,p2,p2,p2,p3,p3,p7,p229,True.intro⟩ (by decide +kernel)

theorem p230941 : Nat.Prime 230941 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,5,1283])
    ⟨p2,p2,p3,p3,p5,p1283,True.intro⟩ (by decide +kernel)

theorem p231109 : Nat.Prime 231109 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,19259])
    ⟨p2,p2,p3,p19259,True.intro⟩ (by decide +kernel)

theorem p231277 : Nat.Prime 231277 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,19273])
    ⟨p2,p2,p3,p19273,True.intro⟩ (by decide +kernel)

theorem p231347 : Nat.Prime 231347 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,131,883])
    ⟨p2,p131,p883,True.intro⟩ (by decide +kernel)

theorem p231461 : Nat.Prime 231461 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,71,163])
    ⟨p2,p2,p5,p71,p163,True.intro⟩ (by decide +kernel)

theorem p231559 : Nat.Prime 231559 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,38593])
    ⟨p2,p3,p38593,True.intro⟩ (by decide +kernel)

theorem p231859 : Nat.Prime 231859 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,11,1171])
    ⟨p2,p3,p3,p11,p1171,True.intro⟩ (by decide +kernel)

theorem p232217 : Nat.Prime 232217 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,29027])
    ⟨p2,p2,p2,p29027,True.intro⟩ (by decide +kernel)

theorem p232591 : Nat.Prime 232591 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,5,7753])
    ⟨p2,p3,p5,p7753,True.intro⟩ (by decide +kernel)

theorem p232663 : Nat.Prime 232663 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,17,2281])
    ⟨p2,p3,p17,p2281,True.intro⟩ (by decide +kernel)

theorem p232753 : Nat.Prime 232753 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,3,13,373])
    ⟨p2,p2,p2,p2,p3,p13,p373,True.intro⟩ (by decide +kernel)

theorem p233021 : Nat.Prime 233021 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,61,191])
    ⟨p2,p2,p5,p61,p191,True.intro⟩ (by decide +kernel)

theorem p233231 : Nat.Prime 233231 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,5,83,281])
    ⟨p2,p5,p83,p281,True.intro⟩ (by decide +kernel)

theorem p233293 : Nat.Prime 233293 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,19441])
    ⟨p2,p2,p3,p19441,True.intro⟩ (by decide +kernel)

theorem p233347 : Nat.Prime 233347 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,38891])
    ⟨p2,p3,p38891,True.intro⟩ (by decide +kernel)

theorem p233357 : Nat.Prime 233357 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,227,257])
    ⟨p2,p2,p227,p257,True.intro⟩ (by decide +kernel)

theorem p233683 : Nat.Prime 233683 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,17,29,79])
    ⟨p2,p3,p17,p29,p79,True.intro⟩ (by decide +kernel)

theorem p233759 : Nat.Prime 233759 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,7,59,283])
    ⟨p2,p7,p59,p283,True.intro⟩ (by decide +kernel)

theorem p234659 : Nat.Prime 234659 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,117329])
    ⟨p2,p117329,True.intro⟩ (by decide +kernel)

theorem p234851 : Nat.Prime 234851 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,5,7,11,61])
    ⟨p2,p5,p5,p7,p11,p61,True.intro⟩ (by decide +kernel)

theorem p235117 : Nat.Prime 235117 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,3,3,7,311])
    ⟨p2,p2,p3,p3,p3,p7,p311,True.intro⟩ (by decide +kernel)

theorem p235241 : Nat.Prime 235241 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,5881])
    ⟨p2,p2,p2,p5,p5881,True.intro⟩ (by decide +kernel)

theorem p235891 : Nat.Prime 235891 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,5,2621])
    ⟨p2,p3,p3,p5,p2621,True.intro⟩ (by decide +kernel)

theorem p236021 : Nat.Prime 236021 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,11801])
    ⟨p2,p2,p5,p11801,True.intro⟩ (by decide +kernel)

theorem p236069 : Nat.Prime 236069 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,8431])
    ⟨p2,p2,p7,p8431,True.intro⟩ (by decide +kernel)

theorem p236387 : Nat.Prime 236387 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,181,653])
    ⟨p2,p181,p653,True.intro⟩ (by decide +kernel)

theorem p236699 : Nat.Prime 236699 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,11,29,53])
    ⟨p2,p7,p11,p29,p53,True.intro⟩ (by decide +kernel)

theorem p237089 : Nat.Prime 237089 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,31,239])
    ⟨p2,p2,p2,p2,p2,p31,p239,True.intro⟩ (by decide +kernel)

theorem p237137 : Nat.Prime 237137 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,14821])
    ⟨p2,p2,p2,p2,p14821,True.intro⟩ (by decide +kernel)

theorem p237301 : Nat.Prime 237301 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,5,7,113])
    ⟨p2,p2,p3,p5,p5,p7,p113,True.intro⟩ (by decide +kernel)

theorem p237791 : Nat.Prime 237791 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,7,43,79])
    ⟨p2,p5,p7,p43,p79,True.intro⟩ (by decide +kernel)

theorem p237821 : Nat.Prime 237821 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,11,23,47])
    ⟨p2,p2,p5,p11,p23,p47,True.intro⟩ (by decide +kernel)

theorem p237911 : Nat.Prime 237911 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,37,643])
    ⟨p2,p5,p37,p643,True.intro⟩ (by decide +kernel)

theorem p238103 : Nat.Prime 238103 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,17,47,149])
    ⟨p2,p17,p47,p149,True.intro⟩ (by decide +kernel)

theorem p238109 : Nat.Prime 238109 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,13,19,241])
    ⟨p2,p2,p13,p19,p241,True.intro⟩ (by decide +kernel)

theorem p238163 : Nat.Prime 238163 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,193,617])
    ⟨p2,p193,p617,True.intro⟩ (by decide +kernel)

theorem p238171 : Nat.Prime 238171 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,5,17,467])
    ⟨p2,p3,p5,p17,p467,True.intro⟩ (by decide +kernel)

theorem p238439 : Nat.Prime 238439 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,29,4111])
    ⟨p2,p29,p4111,True.intro⟩ (by decide +kernel)

theorem p238657 : Nat.Prime 238657 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,2,3,11,113])
    ⟨p2,p2,p2,p2,p2,p2,p3,p11,p113,True.intro⟩ (by decide +kernel)

theorem p238801 : Nat.Prime 238801 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,3,5,5,199])
    ⟨p2,p2,p2,p2,p3,p5,p5,p199,True.intro⟩ (by decide +kernel)

theorem p238939 : Nat.Prime 238939 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,7,5689])
    ⟨p2,p3,p7,p5689,True.intro⟩ (by decide +kernel)

theorem p239017 : Nat.Prime 239017 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,23,433])
    ⟨p2,p2,p2,p3,p23,p433,True.intro⟩ (by decide +kernel)

theorem p239119 : Nat.Prime 239119 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,11,3623])
    ⟨p2,p3,p11,p3623,True.intro⟩ (by decide +kernel)

theorem p239329 : Nat.Prime 239329 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,3,3,277])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p277,True.intro⟩ (by decide +kernel)

theorem p239423 : Nat.Prime 239423 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,59,2029])
    ⟨p2,p59,p2029,True.intro⟩ (by decide +kernel)

theorem p239893 : Nat.Prime 239893 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,3,19991])
    ⟨p2,p2,p3,p19991,True.intro⟩ (by decide +kernel)

theorem p240047 : Nat.Prime 240047 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,19,6317])
    ⟨p2,p19,p6317,True.intro⟩ (by decide +kernel)

theorem p240059 : Nat.Prime 240059 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,13,1319])
    ⟨p2,p7,p13,p1319,True.intro⟩ (by decide +kernel)

theorem p240283 : Nat.Prime 240283 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,7,1907])
    ⟨p2,p3,p3,p7,p1907,True.intro⟩ (by decide +kernel)

theorem p240893 : Nat.Prime 240893 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,60223])
    ⟨p2,p2,p60223,True.intro⟩ (by decide +kernel)

theorem p241291 : Nat.Prime 241291 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,5,7,383])
    ⟨p2,p3,p3,p5,p7,p383,True.intro⟩ (by decide +kernel)

theorem p241453 : Nat.Prime 241453 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,19,353])
    ⟨p2,p2,p3,p3,p19,p353,True.intro⟩ (by decide +kernel)

theorem p241877 : Nat.Prime 241877 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,17,3557])
    ⟨p2,p2,p17,p3557,True.intro⟩ (by decide +kernel)

theorem p241903 : Nat.Prime 241903 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,89,151])
    ⟨p2,p3,p3,p89,p151,True.intro⟩ (by decide +kernel)

theorem p241907 : Nat.Prime 241907 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,37,467])
    ⟨p2,p7,p37,p467,True.intro⟩ (by decide +kernel)

theorem p241931 : Nat.Prime 241931 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,13,1861])
    ⟨p2,p5,p13,p1861,True.intro⟩ (by decide +kernel)

theorem p242069 : Nat.Prime 242069 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,73,829])
    ⟨p2,p2,p73,p829,True.intro⟩ (by decide +kernel)

theorem p242309 : Nat.Prime 242309 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,5507])
    ⟨p2,p2,p11,p5507,True.intro⟩ (by decide +kernel)

theorem p242371 : Nat.Prime 242371 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,5,2693])
    ⟨p2,p3,p3,p5,p2693,True.intro⟩ (by decide +kernel)

theorem p242441 : Nat.Prime 242441 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,5,11,19,29])
    ⟨p2,p2,p2,p5,p11,p19,p29,True.intro⟩ (by decide +kernel)

theorem p242603 : Nat.Prime 242603 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,101,1201])
    ⟨p2,p101,p1201,True.intro⟩ (by decide +kernel)

theorem p242633 : Nat.Prime 242633 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,13,2333])
    ⟨p2,p2,p2,p13,p2333,True.intro⟩ (by decide +kernel)

theorem p242927 : Nat.Prime 242927 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,23,5281])
    ⟨p2,p23,p5281,True.intro⟩ (by decide +kernel)

theorem p243149 : Nat.Prime 243149 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,89,683])
    ⟨p2,p2,p89,p683,True.intro⟩ (by decide +kernel)

theorem p243367 : Nat.Prime 243367 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,47,863])
    ⟨p2,p3,p47,p863,True.intro⟩ (by decide +kernel)

theorem p243401 : Nat.Prime 243401 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,5,1217])
    ⟨p2,p2,p2,p5,p5,p1217,True.intro⟩ (by decide +kernel)

theorem p243433 : Nat.Prime 243433 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,3,7,7,23])
    ⟨p2,p2,p2,p3,p3,p3,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p243487 : Nat.Prime 243487 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,3,3,3,167])
    ⟨p2,p3,p3,p3,p3,p3,p3,p167,True.intro⟩ (by decide +kernel)

theorem p243701 : Nat.Prime 243701 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,5,5,2437])
    ⟨p2,p2,p5,p5,p2437,True.intro⟩ (by decide +kernel)

theorem p244177 : Nat.Prime 244177 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,5087])
    ⟨p2,p2,p2,p2,p3,p5087,True.intro⟩ (by decide +kernel)

theorem p244217 : Nat.Prime 244217 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,7,7,7,89])
    ⟨p2,p2,p2,p7,p7,p7,p89,True.intro⟩ (by decide +kernel)

theorem p244313 : Nat.Prime 244313 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,30539])
    ⟨p2,p2,p2,p30539,True.intro⟩ (by decide +kernel)

theorem p244379 : Nat.Prime 244379 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,19,59,109])
    ⟨p2,p19,p59,p109,True.intro⟩ (by decide +kernel)

theorem p244411 : Nat.Prime 244411 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,8147])
    ⟨p2,p3,p5,p8147,True.intro⟩ (by decide +kernel)

theorem p244481 : Nat.Prime 244481 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,2,5,191])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p191,True.intro⟩ (by decide +kernel)

theorem p244567 : Nat.Prime 244567 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,3,7,647])
    ⟨p2,p3,p3,p3,p7,p647,True.intro⟩ (by decide +kernel)

theorem p245317 : Nat.Prime 245317 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,20443])
    ⟨p2,p2,p3,p20443,True.intro⟩ (by decide +kernel)

theorem p245513 : Nat.Prime 245513 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,30689])
    ⟨p2,p2,p2,p30689,True.intro⟩ (by decide +kernel)

theorem p245591 : Nat.Prime 245591 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,5,41,599])
    ⟨p2,p5,p41,p599,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

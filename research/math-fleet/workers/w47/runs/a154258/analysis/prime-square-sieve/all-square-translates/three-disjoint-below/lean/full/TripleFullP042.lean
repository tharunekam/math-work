import AllSquareTriples
import TripleFullP000
import TripleFullP018
import TripleFullP002
import TripleFullP008
import TripleFullP006
import TripleFullP005
import TripleFullP011
import TripleFullP023
import TripleFullP004
import TripleFullP032
import TripleFullP001
import TripleFullP003
import TripleFullP015
import TripleFullP007
import TripleFullP033
import TripleFullP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p103919 : Nat.Prime 103919 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,223,233])
    ⟨p2,p223,p233,True.intro⟩ (by decide +kernel)

theorem p104053 : Nat.Prime 104053 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,13,23,29])
    ⟨p2,p2,p3,p13,p23,p29,True.intro⟩ (by decide +kernel)

theorem p104059 : Nat.Prime 104059 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,41,47])
    ⟨p2,p3,p3,p3,p41,p47,True.intro⟩ (by decide +kernel)

theorem p104107 : Nat.Prime 104107 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,17351])
    ⟨p2,p3,p17351,True.intro⟩ (by decide +kernel)

theorem p104231 : Nat.Prime 104231 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,1489])
    ⟨p2,p5,p7,p1489,True.intro⟩ (by decide +kernel)

theorem p104323 : Nat.Prime 104323 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,17387])
    ⟨p2,p3,p17387,True.intro⟩ (by decide +kernel)

theorem p104513 : Nat.Prime 104513 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,23,71])
    ⟨p2,p2,p2,p2,p2,p2,p23,p71,True.intro⟩ (by decide +kernel)

theorem p104659 : Nat.Prime 104659 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,17443])
    ⟨p2,p3,p17443,True.intro⟩ (by decide +kernel)

theorem p104761 : Nat.Prime 104761 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,3,3,5,97])
    ⟨p2,p2,p2,p3,p3,p3,p5,p97,True.intro⟩ (by decide +kernel)

theorem p104803 : Nat.Prime 104803 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,17467])
    ⟨p2,p3,p17467,True.intro⟩ (by decide +kernel)

theorem p104849 : Nat.Prime 104849 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,6553])
    ⟨p2,p2,p2,p2,p6553,True.intro⟩ (by decide +kernel)

theorem p104917 : Nat.Prime 104917 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7,1249])
    ⟨p2,p2,p3,p7,p1249,True.intro⟩ (by decide +kernel)

theorem p104947 : Nat.Prime 104947 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,17491])
    ⟨p2,p3,p17491,True.intro⟩ (by decide +kernel)

theorem p104953 : Nat.Prime 104953 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,4373])
    ⟨p2,p2,p2,p3,p4373,True.intro⟩ (by decide +kernel)

theorem p104971 : Nat.Prime 104971 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,3499])
    ⟨p2,p3,p5,p3499,True.intro⟩ (by decide +kernel)

theorem p105037 : Nat.Prime 105037 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,8753])
    ⟨p2,p2,p3,p8753,True.intro⟩ (by decide +kernel)

theorem p105137 : Nat.Prime 105137 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,6571])
    ⟨p2,p2,p2,p2,p6571,True.intro⟩ (by decide +kernel)

theorem p105341 : Nat.Prime 105341 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,23,229])
    ⟨p2,p2,p5,p23,p229,True.intro⟩ (by decide +kernel)

theorem p105389 : Nat.Prime 105389 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,26347])
    ⟨p2,p2,p26347,True.intro⟩ (by decide +kernel)

theorem p105649 : Nat.Prime 105649 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,3,31,71])
    ⟨p2,p2,p2,p2,p3,p31,p71,True.intro⟩ (by decide +kernel)

theorem p105673 : Nat.Prime 105673 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,7,17,37])
    ⟨p2,p2,p2,p3,p7,p17,p37,True.intro⟩ (by decide +kernel)

theorem p105983 : Nat.Prime 105983 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,19,2789])
    ⟨p2,p19,p2789,True.intro⟩ (by decide +kernel)

theorem p106031 : Nat.Prime 106031 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,5,23,461])
    ⟨p2,p5,p23,p461,True.intro⟩ (by decide +kernel)

theorem p106087 : Nat.Prime 106087 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,17681])
    ⟨p2,p3,p17681,True.intro⟩ (by decide +kernel)

theorem p106103 : Nat.Prime 106103 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,53051])
    ⟨p2,p53051,True.intro⟩ (by decide +kernel)

theorem p106207 : Nat.Prime 106207 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,31,571])
    ⟨p2,p3,p31,p571,True.intro⟩ (by decide +kernel)

theorem p106297 : Nat.Prime 106297 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,43,103])
    ⟨p2,p2,p2,p3,p43,p103,True.intro⟩ (by decide +kernel)

theorem p106357 : Nat.Prime 106357 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,8863])
    ⟨p2,p2,p3,p8863,True.intro⟩ (by decide +kernel)

theorem p106433 : Nat.Prime 106433 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,1663])
    ⟨p2,p2,p2,p2,p2,p2,p1663,True.intro⟩ (by decide +kernel)

theorem p106441 : Nat.Prime 106441 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,5,887])
    ⟨p2,p2,p2,p3,p5,p887,True.intro⟩ (by decide +kernel)

theorem p106487 : Nat.Prime 106487 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,37,1439])
    ⟨p2,p37,p1439,True.intro⟩ (by decide +kernel)

theorem p106537 : Nat.Prime 106537 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,23,193])
    ⟨p2,p2,p2,p3,p23,p193,True.intro⟩ (by decide +kernel)

theorem p106543 : Nat.Prime 106543 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,3,1973])
    ⟨p2,p3,p3,p3,p1973,True.intro⟩ (by decide +kernel)

theorem p106649 : Nat.Prime 106649 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,13331])
    ⟨p2,p2,p2,p13331,True.intro⟩ (by decide +kernel)

theorem p106721 : Nat.Prime 106721 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,5,23,29])
    ⟨p2,p2,p2,p2,p2,p5,p23,p29,True.intro⟩ (by decide +kernel)

theorem p106751 : Nat.Prime 106751 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,5,5,5,7,61])
    ⟨p2,p5,p5,p5,p7,p61,True.intro⟩ (by decide +kernel)

theorem p106801 : Nat.Prime 106801 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,3,5,5,89])
    ⟨p2,p2,p2,p2,p3,p5,p5,p89,True.intro⟩ (by decide +kernel)

theorem p106823 : Nat.Prime 106823 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,53411])
    ⟨p2,p53411,True.intro⟩ (by decide +kernel)

theorem p106867 : Nat.Prime 106867 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,1979])
    ⟨p2,p3,p3,p3,p1979,True.intro⟩ (by decide +kernel)

theorem p106937 : Nat.Prime 106937 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,13367])
    ⟨p2,p2,p2,p13367,True.intro⟩ (by decide +kernel)

theorem p107021 : Nat.Prime 107021 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,5,5351])
    ⟨p2,p2,p5,p5351,True.intro⟩ (by decide +kernel)

theorem p107099 : Nat.Prime 107099 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,53549])
    ⟨p2,p53549,True.intro⟩ (by decide +kernel)

theorem p107201 : Nat.Prime 107201 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,2,5,5,67])
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,p67,True.intro⟩ (by decide +kernel)

theorem p107269 : Nat.Prime 107269 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,7,1277])
    ⟨p2,p2,p3,p7,p1277,True.intro⟩ (by decide +kernel)

theorem p107323 : Nat.Prime 107323 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,3,31,577])
    ⟨p2,p3,p31,p577,True.intro⟩ (by decide +kernel)

theorem p107449 : Nat.Prime 107449 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,11,11,37])
    ⟨p2,p2,p2,p3,p11,p11,p37,True.intro⟩ (by decide +kernel)

theorem p107719 : Nat.Prime 107719 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13,1381])
    ⟨p2,p3,p13,p1381,True.intro⟩ (by decide +kernel)

theorem p107747 : Nat.Prime 107747 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,17,3169])
    ⟨p2,p17,p3169,True.intro⟩ (by decide +kernel)

theorem p107839 : Nat.Prime 107839 :=
  prime_packet (g:=15) (width:=18) (qs:=[2,3,3,3,1997])
    ⟨p2,p3,p3,p3,p1997,True.intro⟩ (by decide +kernel)

theorem p107923 : Nat.Prime 107923 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,17987])
    ⟨p2,p3,p17987,True.intro⟩ (by decide +kernel)

theorem p107999 : Nat.Prime 107999 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,11,4909])
    ⟨p2,p11,p4909,True.intro⟩ (by decide +kernel)

theorem p108187 : Nat.Prime 108187 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,13,19,73])
    ⟨p2,p3,p13,p19,p73,True.intro⟩ (by decide +kernel)

theorem p108193 : Nat.Prime 108193 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,3,7,7,23])
    ⟨p2,p2,p2,p2,p2,p3,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p108217 : Nat.Prime 108217 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,3,3,167])
    ⟨p2,p2,p2,p3,p3,p3,p3,p167,True.intro⟩ (by decide +kernel)

theorem p108401 : Nat.Prime 108401 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,5,271])
    ⟨p2,p2,p2,p2,p5,p5,p271,True.intro⟩ (by decide +kernel)

theorem p108503 : Nat.Prime 108503 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,54251])
    ⟨p2,p54251,True.intro⟩ (by decide +kernel)

theorem p108637 : Nat.Prime 108637 :=
  prime_packet (g:=15) (width:=18) (qs:=[2,2,3,11,823])
    ⟨p2,p2,p3,p11,p823,True.intro⟩ (by decide +kernel)

theorem p108761 : Nat.Prime 108761 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,2719])
    ⟨p2,p2,p2,p5,p2719,True.intro⟩ (by decide +kernel)

theorem p108803 : Nat.Prime 108803 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,54401])
    ⟨p2,p54401,True.intro⟩ (by decide +kernel)

theorem p108877 : Nat.Prime 108877 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,43,211])
    ⟨p2,p2,p3,p43,p211,True.intro⟩ (by decide +kernel)

theorem p109121 : Nat.Prime 109121 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,5,11,31])
    ⟨p2,p2,p2,p2,p2,p2,p5,p11,p31,True.intro⟩ (by decide +kernel)

theorem p109133 : Nat.Prime 109133 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,27283])
    ⟨p2,p2,p27283,True.intro⟩ (by decide +kernel)

theorem p109211 : Nat.Prime 109211 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,5,67,163])
    ⟨p2,p5,p67,p163,True.intro⟩ (by decide +kernel)

theorem p109267 : Nat.Prime 109267 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,18211])
    ⟨p2,p3,p18211,True.intro⟩ (by decide +kernel)

theorem p109363 : Nat.Prime 109363 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,11,1657])
    ⟨p2,p3,p11,p1657,True.intro⟩ (by decide +kernel)

theorem p109471 : Nat.Prime 109471 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,41,89])
    ⟨p2,p3,p5,p41,p89,True.intro⟩ (by decide +kernel)

theorem p109507 : Nat.Prime 109507 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,18251])
    ⟨p2,p3,p18251,True.intro⟩ (by decide +kernel)

theorem p109579 : Nat.Prime 109579 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,2609])
    ⟨p2,p3,p7,p2609,True.intro⟩ (by decide +kernel)

theorem p109621 : Nat.Prime 109621 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,3,3,5,7,29])
    ⟨p2,p2,p3,p3,p3,p5,p7,p29,True.intro⟩ (by decide +kernel)

theorem p109721 : Nat.Prime 109721 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,13,211])
    ⟨p2,p2,p2,p5,p13,p211,True.intro⟩ (by decide +kernel)

theorem p109819 : Nat.Prime 109819 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,6101])
    ⟨p2,p3,p3,p6101,True.intro⟩ (by decide +kernel)

theorem p109897 : Nat.Prime 109897 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,3,19,241])
    ⟨p2,p2,p2,p3,p19,p241,True.intro⟩ (by decide +kernel)

theorem p109961 : Nat.Prime 109961 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,2749])
    ⟨p2,p2,p2,p5,p2749,True.intro⟩ (by decide +kernel)

theorem p110083 : Nat.Prime 110083 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,2621])
    ⟨p2,p3,p7,p2621,True.intro⟩ (by decide +kernel)

theorem p110311 : Nat.Prime 110311 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,5,3677])
    ⟨p2,p3,p5,p3677,True.intro⟩ (by decide +kernel)

theorem p110323 : Nat.Prime 110323 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,3,3,227])
    ⟨p2,p3,p3,p3,p3,p3,p227,True.intro⟩ (by decide +kernel)

theorem p110527 : Nat.Prime 110527 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,13,13,109])
    ⟨p2,p3,p13,p13,p109,True.intro⟩ (by decide +kernel)

theorem p110563 : Nat.Prime 110563 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,18427])
    ⟨p2,p3,p18427,True.intro⟩ (by decide +kernel)

theorem p110567 : Nat.Prime 110567 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,59,937])
    ⟨p2,p59,p937,True.intro⟩ (by decide +kernel)

theorem p110641 : Nat.Prime 110641 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,3,5,461])
    ⟨p2,p2,p2,p2,p3,p5,p461,True.intro⟩ (by decide +kernel)

theorem p110749 : Nat.Prime 110749 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,839])
    ⟨p2,p2,p3,p11,p839,True.intro⟩ (by decide +kernel)

theorem p110863 : Nat.Prime 110863 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,3,2053])
    ⟨p2,p3,p3,p3,p2053,True.intro⟩ (by decide +kernel)

theorem p110921 : Nat.Prime 110921 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,47,59])
    ⟨p2,p2,p2,p5,p47,p59,True.intro⟩ (by decide +kernel)

theorem p111029 : Nat.Prime 111029 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,41,677])
    ⟨p2,p2,p41,p677,True.intro⟩ (by decide +kernel)

theorem p111149 : Nat.Prime 111149 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,37,751])
    ⟨p2,p2,p37,p751,True.intro⟩ (by decide +kernel)

theorem p111227 : Nat.Prime 111227 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,19,2927])
    ⟨p2,p19,p2927,True.intro⟩ (by decide +kernel)

theorem p111229 : Nat.Prime 111229 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,13,23,31])
    ⟨p2,p2,p3,p13,p23,p31,True.intro⟩ (by decide +kernel)

theorem p111317 : Nat.Prime 111317 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17,1637])
    ⟨p2,p2,p17,p1637,True.intro⟩ (by decide +kernel)

theorem p111497 : Nat.Prime 111497 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,11,181])
    ⟨p2,p2,p2,p7,p11,p181,True.intro⟩ (by decide +kernel)

theorem p111521 : Nat.Prime 111521 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,5,17,41])
    ⟨p2,p2,p2,p2,p2,p5,p17,p41,True.intro⟩ (by decide +kernel)

theorem p111539 : Nat.Prime 111539 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,7,31,257])
    ⟨p2,p7,p31,p257,True.intro⟩ (by decide +kernel)

theorem p111623 : Nat.Prime 111623 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,7,17,67])
    ⟨p2,p7,p7,p17,p67,True.intro⟩ (by decide +kernel)

theorem p111821 : Nat.Prime 111821 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,5,5591])
    ⟨p2,p2,p5,p5591,True.intro⟩ (by decide +kernel)

theorem p112067 : Nat.Prime 112067 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,137,409])
    ⟨p2,p137,p409,True.intro⟩ (by decide +kernel)

theorem p112139 : Nat.Prime 112139 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,19,227])
    ⟨p2,p13,p19,p227,True.intro⟩ (by decide +kernel)

theorem p112181 : Nat.Prime 112181 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,71,79])
    ⟨p2,p2,p5,p71,p79,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

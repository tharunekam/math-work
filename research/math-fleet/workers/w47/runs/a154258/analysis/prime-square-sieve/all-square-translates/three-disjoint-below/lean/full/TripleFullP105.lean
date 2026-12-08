import AllSquareTriples
import TripleFullP000
import TripleFullP101
import TripleFullP042
import TripleFullP010
import TripleFullP077
import TripleFullP015
import TripleFullP057
import TripleFullP003
import TripleFullP067
import TripleFullP050
import TripleFullP006
import TripleFullP022
import TripleFullP034
import TripleFullP087
import TripleFullP094
import TripleFullP037
import TripleFullP013
import TripleFullP071
import TripleFullP064
import TripleFullP002
import TripleFullP055
import TripleFullP016
import TripleFullP069
import TripleFullP029
import TripleFullP074
import TripleFullP084
import TripleFullP011
import TripleFullP092
import TripleFullP041
import TripleFullP089
import TripleFullP048
import TripleFullP004
import TripleFullP005
import TripleFullP023
import TripleFullP001
import TripleFullP063
import TripleFullP097
import TripleFullP049
import TripleFullP026
import TripleFullP052
import TripleFullP053
import TripleFullP062
import TripleFullP021
import TripleFullP040
import TripleFullP007
import TripleFullP009
import TripleFullP028
import TripleFullP018
import TripleFullP012
import TripleFullP065
import TripleFullP076
import TripleFullP054
import TripleFullP008
import TripleFullP078
import TripleFullP036
import TripleFullP072

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p133003063 : Nat.Prime 133003063 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,3,3,101,149,491])
    ⟨p2,p3,p3,p101,p149,p491,True.intro⟩ (by decide +kernel)

theorem p133054919 : Nat.Prime 133054919 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,66527459])
    ⟨p2,p66527459,True.intro⟩ (by decide +kernel)

theorem p133458691 : Nat.Prime 133458691 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,5,41,108503])
    ⟨p2,p3,p5,p41,p108503,True.intro⟩ (by decide +kernel)

theorem p133711867 : Nat.Prime 133711867 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,3,29,31,8263])
    ⟨p2,p3,p3,p29,p31,p8263,True.intro⟩ (by decide +kernel)

theorem p133923497 : Nat.Prime 133923497 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,7,2391491])
    ⟨p2,p2,p2,p7,p2391491,True.intro⟩ (by decide +kernel)

theorem p134038199 : Nat.Prime 134038199 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,7,19,37,13619])
    ⟨p2,p7,p19,p37,p13619,True.intro⟩ (by decide +kernel)

theorem p134482787 : Nat.Prime 134482787 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,193,348401])
    ⟨p2,p193,p348401,True.intro⟩ (by decide +kernel)

theorem p134576671 : Nat.Prime 134576671 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,5,43,104323])
    ⟨p2,p3,p5,p43,p104323,True.intro⟩ (by decide +kernel)

theorem p134683243 : Nat.Prime 134683243 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,61,151,2437])
    ⟨p2,p3,p61,p151,p2437,True.intro⟩ (by decide +kernel)

theorem p134743663 : Nat.Prime 134743663 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,3,3,3,3,831751])
    ⟨p2,p3,p3,p3,p3,p831751,True.intro⟩ (by decide +kernel)

theorem p134905973 : Nat.Prime 134905973 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,163,206911])
    ⟨p2,p2,p163,p206911,True.intro⟩ (by decide +kernel)

theorem p134917093 : Nat.Prime 134917093 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,281,13337])
    ⟨p2,p2,p3,p3,p281,p13337,True.intro⟩ (by decide +kernel)

theorem p135037603 : Nat.Prime 135037603 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,3,7,241,4447])
    ⟨p2,p3,p3,p7,p241,p4447,True.intro⟩ (by decide +kernel)

theorem p135503149 : Nat.Prime 135503149 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,2,3,11,43,23873])
    ⟨p2,p2,p3,p11,p43,p23873,True.intro⟩ (by decide +kernel)

theorem p135509333 : Nat.Prime 135509333 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,7,79,61261])
    ⟨p2,p2,p7,p79,p61261,True.intro⟩ (by decide +kernel)

theorem p135998033 : Nat.Prime 135998033 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,8499877])
    ⟨p2,p2,p2,p2,p8499877,True.intro⟩ (by decide +kernel)

theorem p136108327 : Nat.Prime 136108327 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,22684721])
    ⟨p2,p3,p22684721,True.intro⟩ (by decide +kernel)

theorem p136297801 : Nat.Prime 136297801 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,2,2,3,3,5,5,75721])
    ⟨p2,p2,p2,p3,p3,p5,p5,p75721,True.intro⟩ (by decide +kernel)

theorem p136372961 : Nat.Prime 136372961 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,2,5,79,10789])
    ⟨p2,p2,p2,p2,p2,p5,p79,p10789,True.intro⟩ (by decide +kernel)

theorem p137368117 : Nat.Prime 137368117 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,3,1271927])
    ⟨p2,p2,p3,p3,p3,p1271927,True.intro⟩ (by decide +kernel)

theorem p137439287 : Nat.Prime 137439287 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,103,667181])
    ⟨p2,p103,p667181,True.intro⟩ (by decide +kernel)

theorem p137526167 : Nat.Prime 137526167 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,68763083])
    ⟨p2,p68763083,True.intro⟩ (by decide +kernel)

theorem p138553487 : Nat.Prime 138553487 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,69276743])
    ⟨p2,p69276743,True.intro⟩ (by decide +kernel)

theorem p139072831 : Nat.Prime 139072831 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,5,13,191,1867])
    ⟨p2,p3,p5,p13,p191,p1867,True.intro⟩ (by decide +kernel)

theorem p139611319 : Nat.Prime 139611319 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,3,7,11,302189])
    ⟨p2,p3,p7,p11,p302189,True.intro⟩ (by decide +kernel)

theorem p139641781 : Nat.Prime 139641781 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,5,151,15413])
    ⟨p2,p2,p3,p5,p151,p15413,True.intro⟩ (by decide +kernel)

theorem p139811129 : Nat.Prime 139811129 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,17,1028023])
    ⟨p2,p2,p2,p17,p1028023,True.intro⟩ (by decide +kernel)

theorem p139893053 : Nat.Prime 139893053 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,13,67,40153])
    ⟨p2,p2,p13,p67,p40153,True.intro⟩ (by decide +kernel)

theorem p140067007 : Nat.Prime 140067007 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,1583,14747])
    ⟨p2,p3,p1583,p14747,True.intro⟩ (by decide +kernel)

theorem p140084783 : Nat.Prime 140084783 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,41,1708351])
    ⟨p2,p41,p1708351,True.intro⟩ (by decide +kernel)

theorem p140435833 : Nat.Prime 140435833 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,3,5851493])
    ⟨p2,p2,p2,p3,p5851493,True.intro⟩ (by decide +kernel)

theorem p140765767 : Nat.Prime 140765767 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,3,23460961])
    ⟨p2,p3,p23460961,True.intro⟩ (by decide +kernel)

theorem p141052913 : Nat.Prime 141052913 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,7,11,13,8807])
    ⟨p2,p2,p2,p2,p7,p11,p13,p8807,True.intro⟩ (by decide +kernel)

theorem p141709819 : Nat.Prime 141709819 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,23618303])
    ⟨p2,p3,p23618303,True.intro⟩ (by decide +kernel)

theorem p142248329 : Nat.Prime 142248329 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,17781041])
    ⟨p2,p2,p2,p17781041,True.intro⟩ (by decide +kernel)

theorem p142811737 : Nat.Prime 142811737 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,3,61,97549])
    ⟨p2,p2,p2,p3,p61,p97549,True.intro⟩ (by decide +kernel)

theorem p143143069 : Nat.Prime 143143069 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,11928589])
    ⟨p2,p2,p3,p11928589,True.intro⟩ (by decide +kernel)

theorem p143193307 : Nat.Prime 143193307 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,23865551])
    ⟨p2,p3,p23865551,True.intro⟩ (by decide +kernel)

theorem p144258347 : Nat.Prime 144258347 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,23,1669,1879])
    ⟨p2,p23,p1669,p1879,True.intro⟩ (by decide +kernel)

theorem p144273559 : Nat.Prime 144273559 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,3,11,13,168151])
    ⟨p2,p3,p11,p13,p168151,True.intro⟩ (by decide +kernel)

theorem p144635203 : Nat.Prime 144635203 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,3,3,2791,2879])
    ⟨p2,p3,p3,p2791,p2879,True.intro⟩ (by decide +kernel)

theorem p146076017 : Nat.Prime 146076017 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,29,83,3793])
    ⟨p2,p2,p2,p2,p29,p83,p3793,True.intro⟩ (by decide +kernel)

theorem p146166737 : Nat.Prime 146166737 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,31,61,4831])
    ⟨p2,p2,p2,p2,p31,p61,p4831,True.intro⟩ (by decide +kernel)

theorem p146302703 : Nat.Prime 146302703 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,7,13,31,25931])
    ⟨p2,p7,p13,p31,p25931,True.intro⟩ (by decide +kernel)

theorem p146415671 : Nat.Prime 146415671 :=
  prime_packet (g:=31) (width:=29) (qs:=[2,5,947,15461])
    ⟨p2,p5,p947,p15461,True.intro⟩ (by decide +kernel)

theorem p146606179 : Nat.Prime 146606179 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,43,568241])
    ⟨p2,p3,p43,p568241,True.intro⟩ (by decide +kernel)

theorem p146636333 : Nat.Prime 146636333 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,36659083])
    ⟨p2,p2,p36659083,True.intro⟩ (by decide +kernel)

theorem p147133699 : Nat.Prime 147133699 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,131,187193])
    ⟨p2,p3,p131,p187193,True.intro⟩ (by decide +kernel)

theorem p147342431 : Nat.Prime 147342431 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,5,83,167,1063])
    ⟨p2,p5,p83,p167,p1063,True.intro⟩ (by decide +kernel)

theorem p147470119 : Nat.Prime 147470119 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,24578353])
    ⟨p2,p3,p24578353,True.intro⟩ (by decide +kernel)

theorem p148709611 : Nat.Prime 148709611 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,3,5,7,7,33721])
    ⟨p2,p3,p3,p5,p7,p7,p33721,True.intro⟩ (by decide +kernel)

theorem p148926857 : Nat.Prime 148926857 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,13,13,59,1867])
    ⟨p2,p2,p2,p13,p13,p59,p1867,True.intro⟩ (by decide +kernel)

theorem p148961413 : Nat.Prime 148961413 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,17,243401])
    ⟨p2,p2,p3,p3,p17,p243401,True.intro⟩ (by decide +kernel)

theorem p149191697 : Nat.Prime 149191697 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,37,252013])
    ⟨p2,p2,p2,p2,p37,p252013,True.intro⟩ (by decide +kernel)

theorem p149232373 : Nat.Prime 149232373 :=
  prime_packet (g:=15) (width:=29) (qs:=[2,2,3,23,540697])
    ⟨p2,p2,p3,p23,p540697,True.intro⟩ (by decide +kernel)

theorem p149408689 : Nat.Prime 149408689 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,2,2,2,3,11,13,21767])
    ⟨p2,p2,p2,p2,p3,p11,p13,p21767,True.intro⟩ (by decide +kernel)

theorem p150424913 : Nat.Prime 150424913 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,11,647,1321])
    ⟨p2,p2,p2,p2,p11,p647,p1321,True.intro⟩ (by decide +kernel)

theorem p150654983 : Nat.Prime 150654983 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,75327491])
    ⟨p2,p75327491,True.intro⟩ (by decide +kernel)

theorem p151032491 : Nat.Prime 151032491 :=
  prime_packet (g:=10) (width:=29) (qs:=[2,5,7,23,93809])
    ⟨p2,p5,p7,p23,p93809,True.intro⟩ (by decide +kernel)

theorem p151212923 : Nat.Prime 151212923 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,7,7,7,53,4159])
    ⟨p2,p7,p7,p7,p53,p4159,True.intro⟩ (by decide +kernel)

theorem p151300519 : Nat.Prime 151300519 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,25216753])
    ⟨p2,p3,p25216753,True.intro⟩ (by decide +kernel)

theorem p151415263 : Nat.Prime 151415263 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,3,3,1487,5657])
    ⟨p2,p3,p3,p1487,p5657,True.intro⟩ (by decide +kernel)

theorem p151457099 : Nat.Prime 151457099 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,13,797,7309])
    ⟨p2,p13,p797,p7309,True.intro⟩ (by decide +kernel)

theorem p151559203 : Nat.Prime 151559203 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,97,260411])
    ⟨p2,p3,p97,p260411,True.intro⟩ (by decide +kernel)

theorem p151625993 : Nat.Prime 151625993 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,7,7,17,61,373])
    ⟨p2,p2,p2,p7,p7,p17,p61,p373,True.intro⟩ (by decide +kernel)

theorem p151831711 : Nat.Prime 151831711 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,3,5,43,39233])
    ⟨p2,p3,p3,p5,p43,p39233,True.intro⟩ (by decide +kernel)

theorem p152008631 : Nat.Prime 152008631 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,5,73,208231])
    ⟨p2,p5,p73,p208231,True.intro⟩ (by decide +kernel)

theorem p152109527 : Nat.Prime 152109527 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,113,449,1499])
    ⟨p2,p113,p449,p1499,True.intro⟩ (by decide +kernel)

theorem p152315441 : Nat.Prime 152315441 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,5,439,4337])
    ⟨p2,p2,p2,p2,p5,p439,p4337,True.intro⟩ (by decide +kernel)

theorem p152487899 : Nat.Prime 152487899 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,4201,18149])
    ⟨p2,p4201,p18149,True.intro⟩ (by decide +kernel)

theorem p152770403 : Nat.Prime 152770403 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,331,230771])
    ⟨p2,p331,p230771,True.intro⟩ (by decide +kernel)

theorem p152842057 : Nat.Prime 152842057 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,3,197,32327])
    ⟨p2,p2,p2,p3,p197,p32327,True.intro⟩ (by decide +kernel)

theorem p153075421 : Nat.Prime 153075421 :=
  prime_packet (g:=10) (width:=29) (qs:=[2,2,3,3,3,3,3,3,5,10499])
    ⟨p2,p2,p3,p3,p3,p3,p3,p3,p5,p10499,True.intro⟩ (by decide +kernel)

theorem p153151807 : Nat.Prime 153151807 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,37,689873])
    ⟨p2,p3,p37,p689873,True.intro⟩ (by decide +kernel)

theorem p153270661 : Nat.Prime 153270661 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,2,3,5,1259,2029])
    ⟨p2,p2,p3,p5,p1259,p2029,True.intro⟩ (by decide +kernel)

theorem p153408533 : Nat.Prime 153408533 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,38352133])
    ⟨p2,p2,p38352133,True.intro⟩ (by decide +kernel)

theorem p153707833 : Nat.Prime 153707833 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,3,3,2134831])
    ⟨p2,p2,p2,p3,p3,p2134831,True.intro⟩ (by decide +kernel)

theorem p153763277 : Nat.Prime 153763277 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,19,2023201])
    ⟨p2,p2,p19,p2023201,True.intro⟩ (by decide +kernel)

theorem p153968081 : Nat.Prime 153968081 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,5,7,274943])
    ⟨p2,p2,p2,p2,p5,p7,p274943,True.intro⟩ (by decide +kernel)

theorem p154414807 : Nat.Prime 154414807 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,3,7,13,43,6577])
    ⟨p2,p3,p7,p13,p43,p6577,True.intro⟩ (by decide +kernel)

theorem p154616459 : Nat.Prime 154616459 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,29,2665801])
    ⟨p2,p29,p2665801,True.intro⟩ (by decide +kernel)

theorem p154907497 : Nat.Prime 154907497 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,3,3,31,69403])
    ⟨p2,p2,p2,p3,p3,p31,p69403,True.intro⟩ (by decide +kernel)

theorem p155683007 : Nat.Prime 155683007 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,3229,24107])
    ⟨p2,p3229,p24107,True.intro⟩ (by decide +kernel)

theorem p155744657 : Nat.Prime 155744657 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,233,41777])
    ⟨p2,p2,p2,p2,p233,p41777,True.intro⟩ (by decide +kernel)

theorem p155829253 : Nat.Prime 155829253 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,47,276293])
    ⟨p2,p2,p3,p47,p276293,True.intro⟩ (by decide +kernel)

theorem p155951797 : Nat.Prime 155951797 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,7,11,13,12983])
    ⟨p2,p2,p3,p7,p11,p13,p12983,True.intro⟩ (by decide +kernel)

theorem p156295981 : Nat.Prime 156295981 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,3,3,5,96479])
    ⟨p2,p2,p3,p3,p3,p3,p5,p96479,True.intro⟩ (by decide +kernel)

theorem p156405371 : Nat.Prime 156405371 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,5,11,1421867])
    ⟨p2,p5,p11,p1421867,True.intro⟩ (by decide +kernel)

theorem p156894641 : Nat.Prime 156894641 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,5,7,29,9661])
    ⟨p2,p2,p2,p2,p5,p7,p29,p9661,True.intro⟩ (by decide +kernel)

theorem p156995231 : Nat.Prime 156995231 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,5,7,2242789])
    ⟨p2,p5,p7,p2242789,True.intro⟩ (by decide +kernel)

theorem p157303217 : Nat.Prime 157303217 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,7,127,11059])
    ⟨p2,p2,p2,p2,p7,p127,p11059,True.intro⟩ (by decide +kernel)

theorem p157405151 : Nat.Prime 157405151 :=
  prime_packet (g:=13) (width:=29) (qs:=[2,5,5,7,7,41,1567])
    ⟨p2,p5,p5,p7,p7,p41,p1567,True.intro⟩ (by decide +kernel)

theorem p157667239 : Nat.Prime 157667239 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,3,89,98419])
    ⟨p2,p3,p3,p89,p98419,True.intro⟩ (by decide +kernel)

theorem p157766771 : Nat.Prime 157766771 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,5,7,7,41,7853])
    ⟨p2,p5,p7,p7,p41,p7853,True.intro⟩ (by decide +kernel)

theorem p157852477 : Nat.Prime 157852477 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,3,3,211,2309])
    ⟨p2,p2,p3,p3,p3,p3,p211,p2309,True.intro⟩ (by decide +kernel)

theorem p158334977 : Nat.Prime 158334977 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,151])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p151,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

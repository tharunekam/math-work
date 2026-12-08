import AllSquareTriples
import TripleFullP000
import TripleFullP019
import TripleFullP084
import TripleFullP001
import TripleFullP002
import TripleFullP016
import TripleFullP014
import TripleFullP003
import TripleFullP079
import TripleFullP005
import TripleFullP029
import TripleFullP022
import TripleFullP004
import TripleFullP059
import TripleFullP051
import TripleFullP033
import TripleFullP056
import TripleFullP025
import TripleFullP036
import TripleFullP028
import TripleFullP085
import TripleFullP018
import TripleFullP046
import TripleFullP069
import TripleFullP006
import TripleFullP054
import TripleFullP015
import TripleFullP064
import TripleFullP044
import TripleFullP012
import TripleFullP080
import TripleFullP060
import TripleFullP008
import TripleFullP047
import TripleFullP023
import TripleFullP011
import TripleFullP007
import TripleFullP013
import TripleFullP050
import TripleFullP021
import TripleFullP009
import TripleFullP017
import TripleFullP043
import TripleFullP053

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p12046231 : Nat.Prime 12046231 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,3,5,7,19121])
    ⟨p2,p3,p3,p5,p7,p19121,True.intro⟩ (by decide +kernel)

theorem p12091139 : Nat.Prime 12091139 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,6045569])
    ⟨p2,p6045569,True.intro⟩ (by decide +kernel)

theorem p12096991 : Nat.Prime 12096991 :=
  prime_packet (g:=6) (width:=25) (qs:=[2,3,3,5,257,523])
    ⟨p2,p3,p3,p5,p257,p523,True.intro⟩ (by decide +kernel)

theorem p12125293 : Nat.Prime 12125293 :=
  prime_packet (g:=6) (width:=25) (qs:=[2,2,3,809,1249])
    ⟨p2,p2,p3,p809,p1249,True.intro⟩ (by decide +kernel)

theorem p12166393 : Nat.Prime 12166393 :=
  prime_packet (g:=13) (width:=25) (qs:=[2,2,2,3,7,139,521])
    ⟨p2,p2,p2,p3,p7,p139,p521,True.intro⟩ (by decide +kernel)

theorem p12193739 : Nat.Prime 12193739 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,419,14551])
    ⟨p2,p419,p14551,True.intro⟩ (by decide +kernel)

theorem p12204767 : Nat.Prime 12204767 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,7,23,29,1307])
    ⟨p2,p7,p23,p29,p1307,True.intro⟩ (by decide +kernel)

theorem p12205511 : Nat.Prime 12205511 :=
  prime_packet (g:=13) (width:=25) (qs:=[2,5,97,12583])
    ⟨p2,p5,p97,p12583,True.intro⟩ (by decide +kernel)

theorem p12262919 : Nat.Prime 12262919 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,31,83,2383])
    ⟨p2,p31,p83,p2383,True.intro⟩ (by decide +kernel)

theorem p12278737 : Nat.Prime 12278737 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,2,2,3,3,3,43,661])
    ⟨p2,p2,p2,p2,p3,p3,p3,p43,p661,True.intro⟩ (by decide +kernel)

theorem p12292349 : Nat.Prime 12292349 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3073087])
    ⟨p2,p2,p3073087,True.intro⟩ (by decide +kernel)

theorem p12314597 : Nat.Prime 12314597 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,7,17,41,631])
    ⟨p2,p2,p7,p17,p41,p631,True.intro⟩ (by decide +kernel)

theorem p12324899 : Nat.Prime 12324899 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,17,89,4073])
    ⟨p2,p17,p89,p4073,True.intro⟩ (by decide +kernel)

theorem p12350467 : Nat.Prime 12350467 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,3,17,40361])
    ⟨p2,p3,p3,p17,p40361,True.intro⟩ (by decide +kernel)

theorem p12361187 : Nat.Prime 12361187 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,257,24049])
    ⟨p2,p257,p24049,True.intro⟩ (by decide +kernel)

theorem p12383233 : Nat.Prime 12383233 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,2,2,2,2,2,2,2,2,3,29,139])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p29,p139,True.intro⟩ (by decide +kernel)

theorem p12418297 : Nat.Prime 12418297 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,2,3,11,17,2767])
    ⟨p2,p2,p2,p3,p11,p17,p2767,True.intro⟩ (by decide +kernel)

theorem p12423581 : Nat.Prime 12423581 :=
  prime_packet (g:=12) (width:=25) (qs:=[2,2,5,13,71,673])
    ⟨p2,p2,p5,p13,p71,p673,True.intro⟩ (by decide +kernel)

theorem p12449951 : Nat.Prime 12449951 :=
  prime_packet (g:=13) (width:=25) (qs:=[2,5,5,17,97,151])
    ⟨p2,p5,p5,p17,p97,p151,True.intro⟩ (by decide +kernel)

theorem p12450931 : Nat.Prime 12450931 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,5,415031])
    ⟨p2,p3,p5,p415031,True.intro⟩ (by decide +kernel)

theorem p12459571 : Nat.Prime 12459571 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,5,415319])
    ⟨p2,p3,p5,p415319,True.intro⟩ (by decide +kernel)

theorem p12461243 : Nat.Prime 12461243 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,29,214849])
    ⟨p2,p29,p214849,True.intro⟩ (by decide +kernel)

theorem p12485059 : Nat.Prime 12485059 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,3,37,56239])
    ⟨p2,p3,p37,p56239,True.intro⟩ (by decide +kernel)

theorem p12503027 : Nat.Prime 12503027 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,19,329027])
    ⟨p2,p19,p329027,True.intro⟩ (by decide +kernel)

theorem p12556231 : Nat.Prime 12556231 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,3,5,53,53,149])
    ⟨p2,p3,p5,p53,p53,p149,True.intro⟩ (by decide +kernel)

theorem p12566821 : Nat.Prime 12566821 :=
  prime_packet (g:=6) (width:=25) (qs:=[2,2,3,5,7,29921])
    ⟨p2,p2,p3,p5,p7,p29921,True.intro⟩ (by decide +kernel)

theorem p12573227 : Nat.Prime 12573227 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,23,443,617])
    ⟨p2,p23,p443,p617,True.intro⟩ (by decide +kernel)

theorem p12598381 : Nat.Prime 12598381 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,2,3,3,5,69991])
    ⟨p2,p2,p3,p3,p5,p69991,True.intro⟩ (by decide +kernel)

theorem p12647681 : Nat.Prime 12647681 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,2,2,2,2,2,2,2,5,41,241])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p41,p241,True.intro⟩ (by decide +kernel)

theorem p12670313 : Nat.Prime 12670313 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,2,41,38629])
    ⟨p2,p2,p2,p41,p38629,True.intro⟩ (by decide +kernel)

theorem p12680807 : Nat.Prime 12680807 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,6340403])
    ⟨p2,p6340403,True.intro⟩ (by decide +kernel)

theorem p12683339 : Nat.Prime 12683339 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,6341669])
    ⟨p2,p6341669,True.intro⟩ (by decide +kernel)

theorem p12699679 : Nat.Prime 12699679 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,953,2221])
    ⟨p2,p3,p953,p2221,True.intro⟩ (by decide +kernel)

theorem p12704089 : Nat.Prime 12704089 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,2,2,3,29,18253])
    ⟨p2,p2,p2,p3,p29,p18253,True.intro⟩ (by decide +kernel)

theorem p12730453 : Nat.Prime 12730453 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3,7,151553])
    ⟨p2,p2,p3,p7,p151553,True.intro⟩ (by decide +kernel)

theorem p12760213 : Nat.Prime 12760213 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,3,1063351])
    ⟨p2,p2,p3,p1063351,True.intro⟩ (by decide +kernel)

theorem p12767977 : Nat.Prime 12767977 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,2,3,3,3,13,4547])
    ⟨p2,p2,p2,p3,p3,p3,p13,p4547,True.intro⟩ (by decide +kernel)

theorem p12772181 : Nat.Prime 12772181 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,5,19,19,29,61])
    ⟨p2,p2,p5,p19,p19,p29,p61,True.intro⟩ (by decide +kernel)

theorem p12796787 : Nat.Prime 12796787 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,23,278191])
    ⟨p2,p23,p278191,True.intro⟩ (by decide +kernel)

theorem p12829909 : Nat.Prime 12829909 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3,7,13,31,379])
    ⟨p2,p2,p3,p7,p13,p31,p379,True.intro⟩ (by decide +kernel)

theorem p12844609 : Nat.Prime 12844609 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,2,2,2,2,2,3,7,19,503])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p19,p503,True.intro⟩ (by decide +kernel)

theorem p12859577 : Nat.Prime 12859577 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,2,23,47,1487])
    ⟨p2,p2,p2,p23,p47,p1487,True.intro⟩ (by decide +kernel)

theorem p12862777 : Nat.Prime 12862777 :=
  prime_packet (g:=10) (width:=25) (qs:=[2,2,2,3,29,18481])
    ⟨p2,p2,p2,p3,p29,p18481,True.intro⟩ (by decide +kernel)

theorem p12910943 : Nat.Prime 12910943 :=
  prime_packet (g:=10) (width:=25) (qs:=[2,11,11,31,1721])
    ⟨p2,p11,p11,p31,p1721,True.intro⟩ (by decide +kernel)

theorem p12954989 : Nat.Prime 12954989 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,229,14143])
    ⟨p2,p2,p229,p14143,True.intro⟩ (by decide +kernel)

theorem p12960581 : Nat.Prime 12960581 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,5,648029])
    ⟨p2,p2,p5,p648029,True.intro⟩ (by decide +kernel)

theorem p12965819 : Nat.Prime 12965819 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,6482909])
    ⟨p2,p6482909,True.intro⟩ (by decide +kernel)

theorem p12978313 : Nat.Prime 12978313 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,2,2,3,29,29,643])
    ⟨p2,p2,p2,p3,p29,p29,p643,True.intro⟩ (by decide +kernel)

theorem p13000301 : Nat.Prime 13000301 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,5,5,130003])
    ⟨p2,p2,p5,p5,p130003,True.intro⟩ (by decide +kernel)

theorem p13012543 : Nat.Prime 13012543 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,3,3,73,3301])
    ⟨p2,p3,p3,p3,p73,p3301,True.intro⟩ (by decide +kernel)

theorem p13044767 : Nat.Prime 13044767 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,7,67,13907])
    ⟨p2,p7,p67,p13907,True.intro⟩ (by decide +kernel)

theorem p13083823 : Nat.Prime 13083823 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,3,3,79,3067])
    ⟨p2,p3,p3,p3,p79,p3067,True.intro⟩ (by decide +kernel)

theorem p13116643 : Nat.Prime 13116643 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,7,11,11,29,89])
    ⟨p2,p3,p7,p11,p11,p29,p89,True.intro⟩ (by decide +kernel)

theorem p13128727 : Nat.Prime 13128727 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,13,17,9901])
    ⟨p2,p3,p13,p17,p9901,True.intro⟩ (by decide +kernel)

theorem p13189277 : Nat.Prime 13189277 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3297319])
    ⟨p2,p2,p3297319,True.intro⟩ (by decide +kernel)

theorem p13213231 : Nat.Prime 13213231 :=
  prime_packet (g:=6) (width:=25) (qs:=[2,3,5,440441])
    ⟨p2,p3,p5,p440441,True.intro⟩ (by decide +kernel)

theorem p13238551 : Nat.Prime 13238551 :=
  prime_packet (g:=6) (width:=25) (qs:=[2,3,3,5,5,13,31,73])
    ⟨p2,p3,p3,p5,p5,p13,p31,p73,True.intro⟩ (by decide +kernel)

theorem p13269679 : Nat.Prime 13269679 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,349,6337])
    ⟨p2,p3,p349,p6337,True.intro⟩ (by decide +kernel)

theorem p13284307 : Nat.Prime 13284307 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,3,7,19,31,179])
    ⟨p2,p3,p3,p7,p19,p31,p179,True.intro⟩ (by decide +kernel)

theorem p13284671 : Nat.Prime 13284671 :=
  prime_packet (g:=21) (width:=25) (qs:=[2,5,7,173,1097])
    ⟨p2,p5,p7,p173,p1097,True.intro⟩ (by decide +kernel)

theorem p13328803 : Nat.Prime 13328803 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,3,113,6553])
    ⟨p2,p3,p3,p113,p6553,True.intro⟩ (by decide +kernel)

theorem p13353367 : Nat.Prime 13353367 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,13,13,13,1013])
    ⟨p2,p3,p13,p13,p13,p1013,True.intro⟩ (by decide +kernel)

theorem p13374227 : Nat.Prime 13374227 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,47,79,1801])
    ⟨p2,p47,p79,p1801,True.intro⟩ (by decide +kernel)

theorem p13376707 : Nat.Prime 13376707 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,7,7,173,263])
    ⟨p2,p3,p7,p7,p173,p263,True.intro⟩ (by decide +kernel)

theorem p13407403 : Nat.Prime 13407403 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,3,163,13709])
    ⟨p2,p3,p163,p13709,True.intro⟩ (by decide +kernel)

theorem p13415071 : Nat.Prime 13415071 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,5,239,1871])
    ⟨p2,p3,p5,p239,p1871,True.intro⟩ (by decide +kernel)

theorem p13423117 : Nat.Prime 13423117 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3,7,159799])
    ⟨p2,p2,p3,p7,p159799,True.intro⟩ (by decide +kernel)

theorem p13468393 : Nat.Prime 13468393 :=
  prime_packet (g:=10) (width:=25) (qs:=[2,2,2,3,3,7,26723])
    ⟨p2,p2,p2,p3,p3,p7,p26723,True.intro⟩ (by decide +kernel)

theorem p13491697 : Nat.Prime 13491697 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,2,2,3,31,9067])
    ⟨p2,p2,p2,p2,p3,p31,p9067,True.intro⟩ (by decide +kernel)

theorem p13507531 : Nat.Prime 13507531 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,5,89,5059])
    ⟨p2,p3,p5,p89,p5059,True.intro⟩ (by decide +kernel)

theorem p13514117 : Nat.Prime 13514117 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,7,11,17,29,89])
    ⟨p2,p2,p7,p11,p17,p29,p89,True.intro⟩ (by decide +kernel)

theorem p13542757 : Nat.Prime 13542757 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,3,761,1483])
    ⟨p2,p2,p3,p761,p1483,True.intro⟩ (by decide +kernel)

theorem p13564361 : Nat.Prime 13564361 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,2,5,31,10939])
    ⟨p2,p2,p2,p5,p31,p10939,True.intro⟩ (by decide +kernel)

theorem p13608961 : Nat.Prime 13608961 :=
  prime_packet (g:=26) (width:=25) (qs:=[2,2,2,2,2,2,2,2,2,2,2,3,5,443])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p443,True.intro⟩ (by decide +kernel)

theorem p13626731 : Nat.Prime 13626731 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,5,13,37,2833])
    ⟨p2,p5,p13,p37,p2833,True.intro⟩ (by decide +kernel)

theorem p13690373 : Nat.Prime 13690373 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,17,201329])
    ⟨p2,p2,p17,p201329,True.intro⟩ (by decide +kernel)

theorem p13695767 : Nat.Prime 13695767 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,7,978269])
    ⟨p2,p7,p978269,True.intro⟩ (by decide +kernel)

theorem p13751207 : Nat.Prime 13751207 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,7,227,4327])
    ⟨p2,p7,p227,p4327,True.intro⟩ (by decide +kernel)

theorem p13773691 : Nat.Prime 13773691 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,3,5,7,21863])
    ⟨p2,p3,p3,p5,p7,p21863,True.intro⟩ (by decide +kernel)

theorem p13784509 : Nat.Prime 13784509 :=
  prime_packet (g:=10) (width:=25) (qs:=[2,2,3,3,71,5393])
    ⟨p2,p2,p3,p3,p71,p5393,True.intro⟩ (by decide +kernel)

theorem p13837427 : Nat.Prime 13837427 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,1009,6857])
    ⟨p2,p1009,p6857,True.intro⟩ (by decide +kernel)

theorem p13844041 : Nat.Prime 13844041 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,2,2,3,5,7,16481])
    ⟨p2,p2,p2,p3,p5,p7,p16481,True.intro⟩ (by decide +kernel)

theorem p13897321 : Nat.Prime 13897321 :=
  prime_packet (g:=19) (width:=25) (qs:=[2,2,2,3,5,115811])
    ⟨p2,p2,p2,p3,p5,p115811,True.intro⟩ (by decide +kernel)

theorem p13913311 : Nat.Prime 13913311 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,3,5,17,27281])
    ⟨p2,p3,p5,p17,p27281,True.intro⟩ (by decide +kernel)

theorem p13944061 : Nat.Prime 13944061 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3,3,5,13,59,101])
    ⟨p2,p2,p3,p3,p5,p13,p59,p101,True.intro⟩ (by decide +kernel)

theorem p13957949 : Nat.Prime 13957949 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,3489487])
    ⟨p2,p2,p3489487,True.intro⟩ (by decide +kernel)

theorem p14050013 : Nat.Prime 14050013 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,131,26813])
    ⟨p2,p2,p131,p26813,True.intro⟩ (by decide +kernel)

theorem p14057507 : Nat.Prime 14057507 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,41,251,683])
    ⟨p2,p41,p251,p683,True.intro⟩ (by decide +kernel)

theorem p14057731 : Nat.Prime 14057731 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,3,5,109,1433])
    ⟨p2,p3,p3,p5,p109,p1433,True.intro⟩ (by decide +kernel)

theorem p14060807 : Nat.Prime 14060807 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,7030403])
    ⟨p2,p7030403,True.intro⟩ (by decide +kernel)

theorem p14067359 : Nat.Prime 14067359 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,7033679])
    ⟨p2,p7033679,True.intro⟩ (by decide +kernel)

theorem p14078879 : Nat.Prime 14078879 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,11,639949])
    ⟨p2,p11,p639949,True.intro⟩ (by decide +kernel)

theorem p14098061 : Nat.Prime 14098061 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,2,5,29,109,223])
    ⟨p2,p2,p5,p29,p109,p223,True.intro⟩ (by decide +kernel)

theorem p14131237 : Nat.Prime 14131237 :=
  prime_packet (g:=6) (width:=25) (qs:=[2,2,3,7,29,5801])
    ⟨p2,p2,p3,p7,p29,p5801,True.intro⟩ (by decide +kernel)

theorem p14162653 : Nat.Prime 14162653 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,2,3,3,7,43,1307])
    ⟨p2,p2,p3,p3,p7,p43,p1307,True.intro⟩ (by decide +kernel)

theorem p14211019 : Nat.Prime 14211019 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,3,3,263167])
    ⟨p2,p3,p3,p3,p263167,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

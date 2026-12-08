import AllSquareTriples
import TripleFullP000
import TripleFullP003
import TripleFullP010
import TripleFullP014
import TripleFullP110
import TripleFullP037
import TripleFullP002
import TripleFullP001
import TripleFullP096
import TripleFullP107
import TripleFullP079
import TripleFullP138
import TripleFullP112
import TripleFullP033
import TripleFullP058
import TripleFullP103
import TripleFullP114
import TripleFullP040
import TripleFullP051
import TripleFullP054
import TripleFullP055
import TripleFullP060
import TripleFullP134
import TripleFullP129
import TripleFullP123
import TripleFullP117
import TripleFullP122
import TripleFullP128
import TripleFullP004
import TripleFullP105
import TripleFullP052
import TripleFullP094
import TripleFullP009
import TripleFullP127
import TripleFullP109
import TripleFullP044
import TripleFullP092
import TripleFullP019
import TripleFullP076
import TripleFullP011
import TripleFullP059
import TripleFullP074
import TripleFullP035
import TripleFullP095
import TripleFullP063
import TripleFullP141
import TripleFullP005
import TripleFullP066
import TripleFullP089
import TripleFullP008
import TripleFullP124
import TripleFullP136
import TripleFullP140
import TripleFullP135
import TripleFullP118
import TripleFullP072
import TripleFullP023
import TripleFullP041
import TripleFullP133
import TripleFullP007
import TripleFullP088
import TripleFullP077
import TripleFullP021
import TripleFullP075
import TripleFullP125
import TripleFullP098
import TripleFullP038
import TripleFullP062
import TripleFullP006
import TripleFullP104
import TripleFullP132
import TripleFullP091
import TripleFullP106
import TripleFullP093
import TripleFullP120
import TripleFullP085
import TripleFullP126
import TripleFullP012
import TripleFullP087
import TripleFullP139
import TripleFullP025
import TripleFullP131
import TripleFullP050
import TripleFullP022
import TripleFullP111
import TripleFullP036

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240187048173 : Nat.Prime 10240187048173 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,2647,8501,12641])
    ⟨p2,p2,p3,p3,p2647,p8501,p12641,True.intro⟩ (by decide +kernel)

theorem p10240187185777 : Nat.Prime 10240187185777 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,19,31,362202433])
    ⟨p2,p2,p2,p2,p3,p19,p31,p362202433,True.intro⟩ (by decide +kernel)

theorem p10240187187407 : Nat.Prime 10240187187407 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,29,463,463,74873])
    ⟨p2,p11,p29,p463,p463,p74873,True.intro⟩ (by decide +kernel)

theorem p10240187500187 : Nat.Prime 10240187500187 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,1777,411616187])
    ⟨p2,p7,p1777,p411616187,True.intro⟩ (by decide +kernel)

theorem p10240188017429 : Nat.Prime 10240188017429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,79,1013,31989791])
    ⟨p2,p2,p79,p1013,p31989791,True.intro⟩ (by decide +kernel)

theorem p10240188017441 : Nat.Prime 10240188017441 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,281,227762189])
    ⟨p2,p2,p2,p2,p2,p5,p281,p227762189,True.intro⟩ (by decide +kernel)

theorem p10240188046097 : Nat.Prime 10240188046097 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,19,29,389,2985979])
    ⟨p2,p2,p2,p2,p19,p29,p389,p2985979,True.intro⟩ (by decide +kernel)

theorem p10240188092297 : Nat.Prime 10240188092297 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280023511537])
    ⟨p2,p2,p2,p1280023511537,True.intro⟩ (by decide +kernel)

theorem p10240188389269 : Nat.Prime 10240188389269 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,1609,530359871])
    ⟨p2,p2,p3,p1609,p530359871,True.intro⟩ (by decide +kernel)

theorem p10240188619567 : Nat.Prime 10240188619567 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,79,57601,375059])
    ⟨p2,p3,p79,p57601,p375059,True.intro⟩ (by decide +kernel)

theorem p10240189079621 : Nat.Prime 10240189079621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,19,281,95899879])
    ⟨p2,p2,p5,p19,p281,p95899879,True.intro⟩ (by decide +kernel)

theorem p10240189102361 : Nat.Prime 10240189102361 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,47,778129871])
    ⟨p2,p2,p2,p5,p7,p47,p778129871,True.intro⟩ (by decide +kernel)

theorem p10240189167293 : Nat.Prime 10240189167293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,53,263,281,93371])
    ⟨p2,p2,p7,p53,p263,p281,p93371,True.intro⟩ (by decide +kernel)

theorem p10240189222013 : Nat.Prime 10240189222013 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,41,224897,277639])
    ⟨p2,p2,p41,p224897,p277639,True.intro⟩ (by decide +kernel)

theorem p10240189267949 : Nat.Prime 10240189267949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,304517,442469])
    ⟨p2,p2,p19,p304517,p442469,True.intro⟩ (by decide +kernel)

theorem p10240189572947 : Nat.Prime 10240189572947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,29,176554992637])
    ⟨p2,p29,p176554992637,True.intro⟩ (by decide +kernel)

theorem p10240189575529 : Nat.Prime 10240189575529 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,11,38788596877])
    ⟨p2,p2,p2,p3,p11,p38788596877,True.intro⟩ (by decide +kernel)

theorem p10240189586747 : Nat.Prime 10240189586747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,7,17,6146572381])
    ⟨p2,p7,p7,p17,p6146572381,True.intro⟩ (by decide +kernel)

theorem p10240189590661 : Nat.Prime 10240189590661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,113,1510352447])
    ⟨p2,p2,p3,p5,p113,p1510352447,True.intro⟩ (by decide +kernel)

theorem p10240189593769 : Nat.Prime 10240189593769 :=
  prime_packet (g:=39) (width:=45) (qs:=[2,2,2,3,3,29,4904305361])
    ⟨p2,p2,p2,p3,p3,p29,p4904305361,True.intro⟩ (by decide +kernel)

theorem p10240189597853 : Nat.Prime 10240189597853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,103,24854829121])
    ⟨p2,p2,p103,p24854829121,True.intro⟩ (by decide +kernel)

theorem p10240189622329 : Nat.Prime 10240189622329 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,3,3191,133711867])
    ⟨p2,p2,p2,p3,p3191,p133711867,True.intro⟩ (by decide +kernel)

theorem p10240189730063 : Nat.Prime 10240189730063 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,231109,22154459])
    ⟨p2,p231109,p22154459,True.intro⟩ (by decide +kernel)

theorem p10240189872217 : Nat.Prime 10240189872217 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,73,5844857233])
    ⟨p2,p2,p2,p3,p73,p5844857233,True.intro⟩ (by decide +kernel)

theorem p10240189880273 : Nat.Prime 10240189880273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11,11,37,43,439,7573])
    ⟨p2,p2,p2,p2,p11,p11,p37,p43,p439,p7573,True.intro⟩ (by decide +kernel)

theorem p10240189908467 : Nat.Prime 10240189908467 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,37,19768706387])
    ⟨p2,p7,p37,p19768706387,True.intro⟩ (by decide +kernel)

theorem p10240189965781 : Nat.Prime 10240189965781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,19,29,309745613])
    ⟨p2,p2,p3,p5,p19,p29,p309745613,True.intro⟩ (by decide +kernel)

theorem p10240190014321 : Nat.Prime 10240190014321 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,5,7,7,2293,126583])
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p7,p2293,p126583,True.intro⟩ (by decide +kernel)

theorem p10240190270839 : Nat.Prime 10240190270839 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,11,2797,18490573])
    ⟨p2,p3,p3,p11,p2797,p18490573,True.intro⟩ (by decide +kernel)

theorem p10240191771989 : Nat.Prime 10240191771989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,67,18481,2067511])
    ⟨p2,p2,p67,p18481,p2067511,True.intro⟩ (by decide +kernel)

theorem p10240192059569 : Nat.Prime 10240192059569 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,173,8831,418921])
    ⟨p2,p2,p2,p2,p173,p8831,p418921,True.intro⟩ (by decide +kernel)

theorem p10240192691879 : Nat.Prime 10240192691879 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,1061,2897,1665767])
    ⟨p2,p1061,p2897,p1665767,True.intro⟩ (by decide +kernel)

theorem p10240192746319 : Nat.Prime 10240192746319 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,66463,25678931])
    ⟨p2,p3,p66463,p25678931,True.intro⟩ (by decide +kernel)

theorem p10240192800007 : Nat.Prime 10240192800007 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,13,215833,608269])
    ⟨p2,p3,p13,p215833,p608269,True.intro⟩ (by decide +kernel)

theorem p10240193727263 : Nat.Prime 10240193727263 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120096863631])
    ⟨p2,p5120096863631,True.intro⟩ (by decide +kernel)

theorem p10240193795561 : Nat.Prime 10240193795561 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,8219,31147931])
    ⟨p2,p2,p2,p5,p8219,p31147931,True.intro⟩ (by decide +kernel)

theorem p10240193798323 : Nat.Prime 10240193798323 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,269,6344605823])
    ⟨p2,p3,p269,p6344605823,True.intro⟩ (by decide +kernel)

theorem p10240193833813 : Nat.Prime 10240193833813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,97,3797,772313])
    ⟨p2,p2,p3,p3,p97,p3797,p772313,True.intro⟩ (by decide +kernel)

theorem p10240193916737 : Nat.Prime 10240193916737 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,7,1987,11503561])
    ⟨p2,p2,p2,p2,p2,p2,p7,p1987,p11503561,True.intro⟩ (by decide +kernel)

theorem p10240194028349 : Nat.Prime 10240194028349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,6421,398699347])
    ⟨p2,p2,p6421,p398699347,True.intro⟩ (by decide +kernel)

theorem p10240194034127 : Nat.Prime 10240194034127 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,89,8218454281])
    ⟨p2,p7,p89,p8218454281,True.intro⟩ (by decide +kernel)

theorem p10240194041159 : Nat.Prime 10240194041159 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5120097020579])
    ⟨p2,p5120097020579,True.intro⟩ (by decide +kernel)

theorem p10240194213677 : Nat.Prime 10240194213677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365721221917])
    ⟨p2,p2,p7,p365721221917,True.intro⟩ (by decide +kernel)

theorem p10240194687733 : Nat.Prime 10240194687733 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,17,293,19035659])
    ⟨p2,p2,p3,p3,p3,p17,p293,p19035659,True.intro⟩ (by decide +kernel)

theorem p10240194694267 : Nat.Prime 10240194694267 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,1741,108922019])
    ⟨p2,p3,p3,p3,p1741,p108922019,True.intro⟩ (by decide +kernel)

theorem p10240194694517 : Nat.Prime 10240194694517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560048673629])
    ⟨p2,p2,p2560048673629,True.intro⟩ (by decide +kernel)

theorem p10240194694573 : Nat.Prime 10240194694573 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,284449852627])
    ⟨p2,p2,p3,p3,p284449852627,True.intro⟩ (by decide +kernel)

theorem p10240194694727 : Nat.Prime 10240194694727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120097347363])
    ⟨p2,p5120097347363,True.intro⟩ (by decide +kernel)

theorem p10240194695483 : Nat.Prime 10240194695483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2393,2139614437])
    ⟨p2,p2393,p2139614437,True.intro⟩ (by decide +kernel)

theorem p10240194697079 : Nat.Prime 10240194697079 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,73,137,373,1372543])
    ⟨p2,p73,p137,p373,p1372543,True.intro⟩ (by decide +kernel)

theorem p10240194701173 : Nat.Prime 10240194701173 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,317,26153,102931])
    ⟨p2,p2,p3,p317,p26153,p102931,True.intro⟩ (by decide +kernel)

theorem p10240194711221 : Nat.Prime 10240194711221 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,19,26947880819])
    ⟨p2,p2,p5,p19,p26947880819,True.intro⟩ (by decide +kernel)

theorem p10240194718973 : Nat.Prime 10240194718973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,134739404197])
    ⟨p2,p2,p19,p134739404197,True.intro⟩ (by decide +kernel)

theorem p10240194815801 : Nat.Prime 10240194815801 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,5503,9304193])
    ⟨p2,p2,p2,p5,p5,p5503,p9304193,True.intro⟩ (by decide +kernel)

theorem p10240194999493 : Nat.Prime 10240194999493 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,61,409,11401253])
    ⟨p2,p2,p3,p3,p61,p409,p11401253,True.intro⟩ (by decide +kernel)

theorem p10240195066949 : Nat.Prime 10240195066949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,11,23,599,2413253])
    ⟨p2,p2,p7,p11,p23,p599,p2413253,True.intro⟩ (by decide +kernel)

theorem p10240195583987 : Nat.Prime 10240195583987 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,31,773,9283,23017])
    ⟨p2,p31,p773,p9283,p23017,True.intro⟩ (by decide +kernel)

theorem p10240195810861 : Nat.Prime 10240195810861 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,5,23,1291,1915939])
    ⟨p2,p2,p3,p3,p5,p23,p1291,p1915939,True.intro⟩ (by decide +kernel)

theorem p10240195898573 : Nat.Prime 10240195898573 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,191,13403397773])
    ⟨p2,p2,p191,p13403397773,True.intro⟩ (by decide +kernel)

theorem p10240195898617 : Nat.Prime 10240195898617 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,41,239,43542691])
    ⟨p2,p2,p2,p3,p41,p239,p43542691,True.intro⟩ (by decide +kernel)

theorem p10240195898641 : Nat.Prime 10240195898641 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,2,3,5,80611,529301])
    ⟨p2,p2,p2,p2,p3,p5,p80611,p529301,True.intro⟩ (by decide +kernel)

theorem p10240195906181 : Nat.Prime 10240195906181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,4651,110085959])
    ⟨p2,p2,p5,p4651,p110085959,True.intro⟩ (by decide +kernel)

theorem p10240195919339 : Nat.Prime 10240195919339 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,37,113,827,19231])
    ⟨p2,p7,p11,p37,p113,p827,p19231,True.intro⟩ (by decide +kernel)

theorem p10240195952837 : Nat.Prime 10240195952837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560048988209])
    ⟨p2,p2,p2560048988209,True.intro⟩ (by decide +kernel)

theorem p10240195952929 : Nat.Prime 10240195952929 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,106668707843])
    ⟨p2,p2,p2,p2,p2,p3,p106668707843,True.intro⟩ (by decide +kernel)

theorem p10240196040761 : Nat.Prime 10240196040761 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,2441,14982437])
    ⟨p2,p2,p2,p5,p7,p2441,p14982437,True.intro⟩ (by decide +kernel)

theorem p10240196224369 : Nat.Prime 10240196224369 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,3,11,109,177929459])
    ⟨p2,p2,p2,p2,p3,p11,p109,p177929459,True.intro⟩ (by decide +kernel)

theorem p10240196242313 : Nat.Prime 10240196242313 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,66541,19236629])
    ⟨p2,p2,p2,p66541,p19236629,True.intro⟩ (by decide +kernel)

theorem p10240196269763 : Nat.Prime 10240196269763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1567,3267452543])
    ⟨p2,p1567,p3267452543,True.intro⟩ (by decide +kernel)

theorem p10240196270669 : Nat.Prime 10240196270669 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,28132407337])
    ⟨p2,p2,p7,p13,p28132407337,True.intro⟩ (by decide +kernel)

theorem p10240196270741 : Nat.Prime 10240196270741 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,19,3847,7004909])
    ⟨p2,p2,p5,p19,p3847,p7004909,True.intro⟩ (by decide +kernel)

theorem p10240196270771 : Nat.Prime 10240196270771 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,67,15283875031])
    ⟨p2,p5,p67,p15283875031,True.intro⟩ (by decide +kernel)

theorem p10240196270779 : Nat.Prime 10240196270779 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,19,10303,2906153])
    ⟨p2,p3,p3,p19,p10303,p2906153,True.intro⟩ (by decide +kernel)

theorem p10240196271059 : Nat.Prime 10240196271059 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,59,1009,6615943])
    ⟨p2,p13,p59,p1009,p6615943,True.intro⟩ (by decide +kernel)

theorem p10240196271719 : Nat.Prime 10240196271719 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,7,7,1873,7969781])
    ⟨p2,p7,p7,p7,p1873,p7969781,True.intro⟩ (by decide +kernel)

theorem p10240196272321 : Nat.Prime 10240196272321 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,2,2,2,3,5,7,1523838731])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p7,p1523838731,True.intro⟩ (by decide +kernel)

theorem p10240196272711 : Nat.Prime 10240196272711 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,17,59,73,1523,3061])
    ⟨p2,p3,p5,p17,p59,p73,p1523,p3061,True.intro⟩ (by decide +kernel)

theorem p10240196288359 : Nat.Prime 10240196288359 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706699381393])
    ⟨p2,p3,p1706699381393,True.intro⟩ (by decide +kernel)

theorem p10240196299381 : Nat.Prime 10240196299381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,23,29,853,99991])
    ⟨p2,p2,p3,p3,p5,p23,p29,p853,p99991,True.intro⟩ (by decide +kernel)

theorem p10240196306159 : Nat.Prime 10240196306159 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,13,157,358374617])
    ⟨p2,p7,p13,p157,p358374617,True.intro⟩ (by decide +kernel)

theorem p10240196345761 : Nat.Prime 10240196345761 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,3,5,21333742387])
    ⟨p2,p2,p2,p2,p2,p3,p5,p21333742387,True.intro⟩ (by decide +kernel)

theorem p10240196345801 : Nat.Prime 10240196345801 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,37,113,389,31481])
    ⟨p2,p2,p2,p5,p5,p37,p113,p389,p31481,True.intro⟩ (by decide +kernel)

theorem p10240196392109 : Nat.Prime 10240196392109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560049098027])
    ⟨p2,p2,p2560049098027,True.intro⟩ (by decide +kernel)

theorem p10240196588543 : Nat.Prime 10240196588543 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,61,83936037611])
    ⟨p2,p61,p83936037611,True.intro⟩ (by decide +kernel)

theorem p10240196643823 : Nat.Prime 10240196643823 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,206341,8271257])
    ⟨p2,p3,p206341,p8271257,True.intro⟩ (by decide +kernel)

theorem p10240196663573 : Nat.Prime 10240196663573 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,61,41968019113])
    ⟨p2,p2,p61,p41968019113,True.intro⟩ (by decide +kernel)

theorem p10240196872751 : Nat.Prime 10240196872751 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,5,5,5,13,53,2399,24781])
    ⟨p2,p5,p5,p5,p13,p53,p2399,p24781,True.intro⟩ (by decide +kernel)

theorem p10240197102167 : Nat.Prime 10240197102167 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120098551083])
    ⟨p2,p5120098551083,True.intro⟩ (by decide +kernel)

theorem p10240197244297 : Nat.Prime 10240197244297 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,426674885179])
    ⟨p2,p2,p2,p3,p426674885179,True.intro⟩ (by decide +kernel)

theorem p10240197244913 : Nat.Prime 10240197244913 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,59,593,599,30539])
    ⟨p2,p2,p2,p2,p59,p593,p599,p30539,True.intro⟩ (by decide +kernel)

theorem p10240197247481 : Nat.Prime 10240197247481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,256004931187])
    ⟨p2,p2,p2,p5,p256004931187,True.intro⟩ (by decide +kernel)

theorem p10240197387001 : Nat.Prime 10240197387001 :=
  prime_packet (g:=41) (width:=45) (qs:=[2,2,2,3,5,5,5,7,487628447])
    ⟨p2,p2,p2,p3,p5,p5,p5,p7,p487628447,True.intro⟩ (by decide +kernel)

theorem p10240197610241 : Nat.Prime 10240197610241 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,5,13,19,59,79,6949])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p13,p19,p59,p79,p6949,True.intro⟩ (by decide +kernel)

theorem p10240197637301 : Nat.Prime 10240197637301 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,17,43,140084783])
    ⟨p2,p2,p5,p5,p17,p43,p140084783,True.intro⟩ (by decide +kernel)

theorem p10240198076921 : Nat.Prime 10240198076921 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,17,9949,216233])
    ⟨p2,p2,p2,p5,p7,p17,p9949,p216233,True.intro⟩ (by decide +kernel)

theorem p10240198208129 : Nat.Prime 10240198208129 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,7,359,457,69661])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p359,p457,p69661,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

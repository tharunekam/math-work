import AllSquareTriples
import TripleFullP000
import TripleFullP126
import TripleFullP001
import TripleFullP005
import TripleFullP006
import TripleFullP027
import TripleFullP036
import TripleFullP008
import TripleFullP075
import TripleFullP032
import TripleFullP058
import TripleFullP009
import TripleFullP134
import TripleFullP002
import TripleFullP045
import TripleFullP061
import TripleFullP115
import TripleFullP124
import TripleFullP080
import TripleFullP103
import TripleFullP003
import TripleFullP136
import TripleFullP048
import TripleFullP087
import TripleFullP028
import TripleFullP106
import TripleFullP112
import TripleFullP013
import TripleFullP121
import TripleFullP004
import TripleFullP082
import TripleFullP111
import TripleFullP140
import TripleFullP059
import TripleFullP037
import TripleFullP139
import TripleFullP020
import TripleFullP088
import TripleFullP064
import TripleFullP090
import TripleFullP133
import TripleFullP029
import TripleFullP043
import TripleFullP108
import TripleFullP142
import TripleFullP076
import TripleFullP052
import TripleFullP074
import TripleFullP141
import TripleFullP105
import TripleFullP041
import TripleFullP095
import TripleFullP067
import TripleFullP071
import TripleFullP137
import TripleFullP101
import TripleFullP117
import TripleFullP109
import TripleFullP044
import TripleFullP092
import TripleFullP131
import TripleFullP033
import TripleFullP079
import TripleFullP069
import TripleFullP104
import TripleFullP031
import TripleFullP138
import TripleFullP107
import TripleFullP114
import TripleFullP125
import TripleFullP091
import TripleFullP021
import TripleFullP022
import TripleFullP099
import TripleFullP113
import TripleFullP086
import TripleFullP096
import TripleFullP116
import TripleFullP062
import TripleFullP065
import TripleFullP089
import TripleFullP017
import TripleFullP038
import TripleFullP093
import TripleFullP055
import TripleFullP119
import TripleFullP011
import TripleFullP072
import TripleFullP100
import TripleFullP034
import TripleFullP132

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240516255817 : Nat.Prime 10240516255817 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,11,16624214701])
    ⟨p2,p2,p2,p7,p11,p16624214701,True.intro⟩ (by decide +kernel)

theorem p10240516256741 : Nat.Prime 10240516256741 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,11,17,67,67,79,1103])
    ⟨p2,p2,p5,p7,p11,p17,p67,p67,p79,p1103,True.intro⟩ (by decide +kernel)

theorem p10240516280503 : Nat.Prime 10240516280503 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,101,311,4157,4357])
    ⟨p2,p3,p3,p101,p311,p4157,p4357,True.intro⟩ (by decide +kernel)

theorem p10240516282519 : Nat.Prime 10240516282519 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,73,35617,72937])
    ⟨p2,p3,p3,p3,p73,p35617,p72937,True.intro⟩ (by decide +kernel)

theorem p10240516282561 : Nat.Prime 10240516282561 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,2,2,2,3,5,5879,1814459])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p5879,p1814459,True.intro⟩ (by decide +kernel)

theorem p10240516306133 : Nat.Prime 10240516306133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,19,49853,386117])
    ⟨p2,p2,p7,p19,p49853,p386117,True.intro⟩ (by decide +kernel)

theorem p10240516316089 : Nat.Prime 10240516316089 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,19,19,7349,53611])
    ⟨p2,p2,p2,p3,p3,p19,p19,p7349,p53611,True.intro⟩ (by decide +kernel)

theorem p10240516348553 : Nat.Prime 10240516348553 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,182866363367])
    ⟨p2,p2,p2,p7,p182866363367,True.intro⟩ (by decide +kernel)

theorem p10240516349501 : Nat.Prime 10240516349501 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,5,5,97,1489,141803])
    ⟨p2,p2,p5,p5,p5,p97,p1489,p141803,True.intro⟩ (by decide +kernel)

theorem p10240516357541 : Nat.Prime 10240516357541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,31,4871,484411])
    ⟨p2,p2,p5,p7,p31,p4871,p484411,True.intro⟩ (by decide +kernel)

theorem p10240516370173 : Nat.Prime 10240516370173 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,11,71,1092671401])
    ⟨p2,p2,p3,p11,p71,p1092671401,True.intro⟩ (by decide +kernel)

theorem p10240516370369 : Nat.Prime 10240516370369 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,17,9412239311])
    ⟨p2,p2,p2,p2,p2,p2,p17,p9412239311,True.intro⟩ (by decide +kernel)

theorem p10240516370411 : Nat.Prime 10240516370411 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,47,73,89,3353599])
    ⟨p2,p5,p47,p73,p89,p3353599,True.intro⟩ (by decide +kernel)

theorem p10240516371199 : Nat.Prime 10240516371199 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,23,761,97512011])
    ⟨p2,p3,p23,p761,p97512011,True.intro⟩ (by decide +kernel)

theorem p10240516371529 : Nat.Prime 10240516371529 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,3,37,457,1913,4397])
    ⟨p2,p2,p2,p3,p3,p37,p457,p1913,p4397,True.intro⟩ (by decide +kernel)

theorem p10240516398869 : Nat.Prime 10240516398869 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365732728531])
    ⟨p2,p2,p7,p365732728531,True.intro⟩ (by decide +kernel)

theorem p10240516423073 : Nat.Prime 10240516423073 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,13,29,4703,180491])
    ⟨p2,p2,p2,p2,p2,p13,p29,p4703,p180491,True.intro⟩ (by decide +kernel)

theorem p10240516512277 : Nat.Prime 10240516512277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,29,37,89,8936159])
    ⟨p2,p2,p3,p29,p37,p89,p8936159,True.intro⟩ (by decide +kernel)

theorem p10240516526483 : Nat.Prime 10240516526483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,67,39631,175303])
    ⟨p2,p11,p67,p39631,p175303,True.intro⟩ (by decide +kernel)

theorem p10240516538143 : Nat.Prime 10240516538143 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,823,188528969])
    ⟨p2,p3,p11,p823,p188528969,True.intro⟩ (by decide +kernel)

theorem p10240516544971 : Nat.Prime 10240516544971 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,607,562356757])
    ⟨p2,p3,p5,p607,p562356757,True.intro⟩ (by decide +kernel)

theorem p10240516545631 : Nat.Prime 10240516545631 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,5,7,23,227,797,11719])
    ⟨p2,p3,p5,p7,p23,p227,p797,p11719,True.intro⟩ (by decide +kernel)

theorem p10240516546079 : Nat.Prime 10240516546079 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,13,13,4328198033])
    ⟨p2,p7,p13,p13,p4328198033,True.intro⟩ (by decide +kernel)

theorem p10240516553959 : Nat.Prime 10240516553959 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,41,3319,4180789])
    ⟨p2,p3,p3,p41,p3319,p4180789,True.intro⟩ (by decide +kernel)

theorem p10240516579849 : Nat.Prime 10240516579849 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,977,436733051])
    ⟨p2,p2,p2,p3,p977,p436733051,True.intro⟩ (by decide +kernel)

theorem p10240516599199 : Nat.Prime 10240516599199 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,1706752766533])
    ⟨p2,p3,p1706752766533,True.intro⟩ (by decide +kernel)

theorem p10240516600183 : Nat.Prime 10240516600183 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,11,67,1847,417941])
    ⟨p2,p3,p3,p11,p67,p1847,p417941,True.intro⟩ (by decide +kernel)

theorem p10240516600793 : Nat.Prime 10240516600793 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2251,7691,73939])
    ⟨p2,p2,p2,p2251,p7691,p73939,True.intro⟩ (by decide +kernel)

theorem p10240516675313 : Nat.Prime 10240516675313 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,7,11,8312107691])
    ⟨p2,p2,p2,p2,p7,p11,p8312107691,True.intro⟩ (by decide +kernel)

theorem p10240516688057 : Nat.Prime 10240516688057 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280064586007])
    ⟨p2,p2,p2,p1280064586007,True.intro⟩ (by decide +kernel)

theorem p10240516688599 : Nat.Prime 10240516688599 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,3,7,7,7,23,127,21031])
    ⟨p2,p3,p3,p3,p3,p3,p7,p7,p7,p23,p127,p21031,True.intro⟩ (by decide +kernel)

theorem p10240516696079 : Nat.Prime 10240516696079 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,29,29,601,10130279])
    ⟨p2,p29,p29,p601,p10130279,True.intro⟩ (by decide +kernel)

theorem p10240516722901 : Nat.Prime 10240516722901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,71,733,655901])
    ⟨p2,p2,p3,p5,p5,p71,p733,p655901,True.intro⟩ (by decide +kernel)

theorem p10240516726639 : Nat.Prime 10240516726639 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,11,11329,13695767])
    ⟨p2,p3,p11,p11329,p13695767,True.intro⟩ (by decide +kernel)

theorem p10240516755317 : Nat.Prime 10240516755317 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,150595834637])
    ⟨p2,p2,p17,p150595834637,True.intro⟩ (by decide +kernel)

theorem p10240516794899 : Nat.Prime 10240516794899 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,393866030573])
    ⟨p2,p13,p393866030573,True.intro⟩ (by decide +kernel)

theorem p10240516802651 : Nat.Prime 10240516802651 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,43,39857,119503])
    ⟨p2,p5,p5,p43,p39857,p119503,True.intro⟩ (by decide +kernel)

theorem p10240516812611 : Nat.Prime 10240516812611 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,599,244228877])
    ⟨p2,p5,p7,p599,p244228877,True.intro⟩ (by decide +kernel)

theorem p10240516823611 : Nat.Prime 10240516823611 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,3,5,341350560787])
    ⟨p2,p3,p5,p341350560787,True.intro⟩ (by decide +kernel)

theorem p10240516829567 : Nat.Prime 10240516829567 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120258414783])
    ⟨p2,p5120258414783,True.intro⟩ (by decide +kernel)

theorem p10240516829947 : Nat.Prime 10240516829947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,13,17,3739,2065489])
    ⟨p2,p3,p13,p17,p3739,p2065489,True.intro⟩ (by decide +kernel)

theorem p10240516830353 : Nat.Prime 10240516830353 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,31,47,439280921])
    ⟨p2,p2,p2,p2,p31,p47,p439280921,True.intro⟩ (by decide +kernel)

theorem p10240516830409 : Nat.Prime 10240516830409 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,241877,1764071])
    ⟨p2,p2,p2,p3,p241877,p1764071,True.intro⟩ (by decide +kernel)

theorem p10240516830697 : Nat.Prime 10240516830697 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,29,14713386251])
    ⟨p2,p2,p2,p3,p29,p14713386251,True.intro⟩ (by decide +kernel)

theorem p10240516831829 : Nat.Prime 10240516831829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560129207957])
    ⟨p2,p2,p2560129207957,True.intro⟩ (by decide +kernel)

theorem p10240516834447 : Nat.Prime 10240516834447 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,577,155683007])
    ⟨p2,p3,p19,p577,p155683007,True.intro⟩ (by decide +kernel)

theorem p10240516858973 : Nat.Prime 10240516858973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,97327,26304409])
    ⟨p2,p2,p97327,p26304409,True.intro⟩ (by decide +kernel)

theorem p10240516892531 : Nat.Prime 10240516892531 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,820133,1248641])
    ⟨p2,p5,p820133,p1248641,True.intro⟩ (by decide +kernel)

theorem p10240516922513 : Nat.Prime 10240516922513 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640032307657])
    ⟨p2,p2,p2,p2,p640032307657,True.intro⟩ (by decide +kernel)

theorem p10240516926089 : Nat.Prime 10240516926089 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,127,151,66749993])
    ⟨p2,p2,p2,p127,p151,p66749993,True.intro⟩ (by decide +kernel)

theorem p10240516926317 : Nat.Prime 10240516926317 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1409,1816983131])
    ⟨p2,p2,p1409,p1816983131,True.intro⟩ (by decide +kernel)

theorem p10240516944949 : Nat.Prime 10240516944949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,2711,314782889])
    ⟨p2,p2,p3,p2711,p314782889,True.intro⟩ (by decide +kernel)

theorem p10240517064473 : Nat.Prime 10240517064473 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2837,3583,125929])
    ⟨p2,p2,p2,p2837,p3583,p125929,True.intro⟩ (by decide +kernel)

theorem p10240517067217 : Nat.Prime 10240517067217 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,1409,151415263])
    ⟨p2,p2,p2,p2,p3,p1409,p151415263,True.intro⟩ (by decide +kernel)

theorem p10240517068421 : Nat.Prime 10240517068421 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,23,1319,16877933])
    ⟨p2,p2,p5,p23,p1319,p16877933,True.intro⟩ (by decide +kernel)

theorem p10240517070733 : Nat.Prime 10240517070733 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,197,333220001])
    ⟨p2,p2,p3,p13,p197,p333220001,True.intro⟩ (by decide +kernel)

theorem p10240517081027 : Nat.Prime 10240517081027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,79,64813399247])
    ⟨p2,p79,p64813399247,True.intro⟩ (by decide +kernel)

theorem p10240517089381 : Nat.Prime 10240517089381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,55441,3078503])
    ⟨p2,p2,p3,p5,p55441,p3078503,True.intro⟩ (by decide +kernel)

theorem p10240517106661 : Nat.Prime 10240517106661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,29,43,139,984667])
    ⟨p2,p2,p3,p5,p29,p43,p139,p984667,True.intro⟩ (by decide +kernel)

theorem p10240517111933 : Nat.Prime 10240517111933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,20357,125761619])
    ⟨p2,p2,p20357,p125761619,True.intro⟩ (by decide +kernel)

theorem p10240517116009 : Nat.Prime 10240517116009 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,3,3,59,109,149,49477])
    ⟨p2,p2,p2,p3,p3,p3,p59,p109,p149,p49477,True.intro⟩ (by decide +kernel)

theorem p10240517127397 : Nat.Prime 10240517127397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853376427283])
    ⟨p2,p2,p3,p853376427283,True.intro⟩ (by decide +kernel)

theorem p10240517135477 : Nat.Prime 10240517135477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,47,3833,14211019])
    ⟨p2,p2,p47,p3833,p14211019,True.intro⟩ (by decide +kernel)

theorem p10240517143247 : Nat.Prime 10240517143247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,1723,228593177])
    ⟨p2,p13,p1723,p228593177,True.intro⟩ (by decide +kernel)

theorem p10240517148131 : Nat.Prime 10240517148131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,29,41,861271417])
    ⟨p2,p5,p29,p41,p861271417,True.intro⟩ (by decide +kernel)

theorem p10240517156117 : Nat.Prime 10240517156117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,19,10364895907])
    ⟨p2,p2,p13,p19,p10364895907,True.intro⟩ (by decide +kernel)

theorem p10240517165843 : Nat.Prime 10240517165843 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,41,124884355681])
    ⟨p2,p41,p124884355681,True.intro⟩ (by decide +kernel)

theorem p10240517184269 : Nat.Prime 10240517184269 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,311,2927,401773])
    ⟨p2,p2,p7,p311,p2927,p401773,True.intro⟩ (by decide +kernel)

theorem p10240517194513 : Nat.Prime 10240517194513 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,11,1277,15187877])
    ⟨p2,p2,p2,p2,p3,p11,p1277,p15187877,True.intro⟩ (by decide +kernel)

theorem p10240517200993 : Nat.Prime 10240517200993 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,3,13,23,331,877,1229])
    ⟨p2,p2,p2,p2,p2,p3,p13,p23,p331,p877,p1229,True.intro⟩ (by decide +kernel)

theorem p10240517201273 : Nat.Prime 10240517201273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2341,22153,24683])
    ⟨p2,p2,p2,p2341,p22153,p24683,True.intro⟩ (by decide +kernel)

theorem p10240517201459 : Nat.Prime 10240517201459 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,139,773,47653807])
    ⟨p2,p139,p773,p47653807,True.intro⟩ (by decide +kernel)

theorem p10240517202281 : Nat.Prime 10240517202281 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,17,23,654764527])
    ⟨p2,p2,p2,p5,p17,p23,p654764527,True.intro⟩ (by decide +kernel)

theorem p10240517202413 : Nat.Prime 10240517202413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,7,997,7486393])
    ⟨p2,p2,p7,p7,p7,p997,p7486393,True.intro⟩ (by decide +kernel)

theorem p10240517202427 : Nat.Prime 10240517202427 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,81273946051])
    ⟨p2,p3,p3,p7,p81273946051,True.intro⟩ (by decide +kernel)

theorem p10240517204017 : Nat.Prime 10240517204017 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,11,659,29430833])
    ⟨p2,p2,p2,p2,p3,p11,p659,p29430833,True.intro⟩ (by decide +kernel)

theorem p10240517205433 : Nat.Prime 10240517205433 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3,499,95009623])
    ⟨p2,p2,p2,p3,p3,p3,p499,p95009623,True.intro⟩ (by decide +kernel)

theorem p10240517231069 : Nat.Prime 10240517231069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2113,1211608759])
    ⟨p2,p2,p2113,p1211608759,True.intro⟩ (by decide +kernel)

theorem p10240517255723 : Nat.Prime 10240517255723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,540871,728207])
    ⟨p2,p13,p540871,p728207,True.intro⟩ (by decide +kernel)

theorem p10240517256709 : Nat.Prime 10240517256709 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,76831,11107189])
    ⟨p2,p2,p3,p76831,p11107189,True.intro⟩ (by decide +kernel)

theorem p10240517264567 : Nat.Prime 10240517264567 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,61,174017,482359])
    ⟨p2,p61,p174017,p482359,True.intro⟩ (by decide +kernel)

theorem p10240517290873 : Nat.Prime 10240517290873 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,11,43,15661,57601])
    ⟨p2,p2,p2,p3,p11,p43,p15661,p57601,True.intro⟩ (by decide +kernel)

theorem p10240517292847 : Nat.Prime 10240517292847 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,81307,20991463])
    ⟨p2,p3,p81307,p20991463,True.intro⟩ (by decide +kernel)

theorem p10240517323823 : Nat.Prime 10240517323823 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,151,114073,297257])
    ⟨p2,p151,p114073,p297257,True.intro⟩ (by decide +kernel)

theorem p10240517344529 : Nat.Prime 10240517344529 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,269,2379302357])
    ⟨p2,p2,p2,p2,p269,p2379302357,True.intro⟩ (by decide +kernel)

theorem p10240517357431 : Nat.Prime 10240517357431 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,37,9225691313])
    ⟨p2,p3,p5,p37,p9225691313,True.intro⟩ (by decide +kernel)

theorem p10240517370623 : Nat.Prime 10240517370623 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,991,67100773])
    ⟨p2,p7,p11,p991,p67100773,True.intro⟩ (by decide +kernel)

theorem p10240517418421 : Nat.Prime 10240517418421 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,2287,74628461])
    ⟨p2,p2,p3,p5,p2287,p74628461,True.intro⟩ (by decide +kernel)

theorem p10240517430859 : Nat.Prime 10240517430859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,13,9001,1326001])
    ⟨p2,p3,p11,p13,p9001,p1326001,True.intro⟩ (by decide +kernel)

theorem p10240517432333 : Nat.Prime 10240517432333 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,53,71,61849331])
    ⟨p2,p2,p11,p53,p71,p61849331,True.intro⟩ (by decide +kernel)

theorem p10240517432393 : Nat.Prime 10240517432393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,17,37,2543,61559])
    ⟨p2,p2,p2,p13,p17,p37,p2543,p61559,True.intro⟩ (by decide +kernel)

theorem p10240517433547 : Nat.Prime 10240517433547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,43,59,224248181])
    ⟨p2,p3,p3,p43,p59,p224248181,True.intro⟩ (by decide +kernel)

theorem p10240517436571 : Nat.Prime 10240517436571 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,113783527073])
    ⟨p2,p3,p3,p5,p113783527073,True.intro⟩ (by decide +kernel)

theorem p10240517437561 : Nat.Prime 10240517437561 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,5,17,113,3217,4603])
    ⟨p2,p2,p2,p3,p3,p5,p17,p113,p3217,p4603,True.intro⟩ (by decide +kernel)

theorem p10240517439323 : Nat.Prime 10240517439323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,859,6907,862997])
    ⟨p2,p859,p6907,p862997,True.intro⟩ (by decide +kernel)

theorem p10240517439937 : Nat.Prime 10240517439937 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,3,7,31,83,987101])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p7,p31,p83,p987101,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

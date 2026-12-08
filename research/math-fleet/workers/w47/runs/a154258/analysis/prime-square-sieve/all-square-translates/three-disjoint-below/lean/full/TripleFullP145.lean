import AllSquareTriples
import TripleFullP000
import TripleFullP022
import TripleFullP107
import TripleFullP129
import TripleFullP115
import TripleFullP001
import TripleFullP095
import TripleFullP140
import TripleFullP002
import TripleFullP008
import TripleFullP035
import TripleFullP061
import TripleFullP136
import TripleFullP015
import TripleFullP073
import TripleFullP128
import TripleFullP017
import TripleFullP047
import TripleFullP096
import TripleFullP005
import TripleFullP113
import TripleFullP013
import TripleFullP102
import TripleFullP011
import TripleFullP075
import TripleFullP132
import TripleFullP026
import TripleFullP037
import TripleFullP070
import TripleFullP036
import TripleFullP074
import TripleFullP007
import TripleFullP081
import TripleFullP122
import TripleFullP133
import TripleFullP030
import TripleFullP097
import TripleFullP083
import TripleFullP134
import TripleFullP090
import TripleFullP100
import TripleFullP110
import TripleFullP050
import TripleFullP004
import TripleFullP108
import TripleFullP003
import TripleFullP040
import TripleFullP137
import TripleFullP123
import TripleFullP109
import TripleFullP141
import TripleFullP105
import TripleFullP101
import TripleFullP130
import TripleFullP138
import TripleFullP084
import TripleFullP121
import TripleFullP120
import TripleFullP124
import TripleFullP135
import TripleFullP016
import TripleFullP038
import TripleFullP092
import TripleFullP048
import TripleFullP080
import TripleFullP118
import TripleFullP055
import TripleFullP043
import TripleFullP066
import TripleFullP082
import TripleFullP064
import TripleFullP117
import TripleFullP131
import TripleFullP125
import TripleFullP060
import TripleFullP086
import TripleFullP045
import TripleFullP063
import TripleFullP087

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240009972607 : Nat.Prime 10240009972607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,24533,208698691])
    ⟨p2,p24533,p208698691,True.intro⟩ (by decide +kernel)

theorem p10240009980461 : Nat.Prime 10240009980461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,39384653771])
    ⟨p2,p2,p5,p13,p39384653771,True.intro⟩ (by decide +kernel)

theorem p10240010027041 : Nat.Prime 10240010027041 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,2,3,5,19,1122808117])
    ⟨p2,p2,p2,p2,p2,p3,p5,p19,p1122808117,True.intro⟩ (by decide +kernel)

theorem p10240010027651 : Nat.Prime 10240010027651 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,13,577,27303053])
    ⟨p2,p5,p5,p13,p577,p27303053,True.intro⟩ (by decide +kernel)

theorem p10240010106773 : Nat.Prime 10240010106773 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560002526693])
    ⟨p2,p2,p2560002526693,True.intro⟩ (by decide +kernel)

theorem p10240010106841 : Nat.Prime 10240010106841 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,3,5,19,137,1663,6571])
    ⟨p2,p2,p2,p3,p3,p5,p19,p137,p1663,p6571,True.intro⟩ (by decide +kernel)

theorem p10240010121437 : Nat.Prime 10240010121437 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,79,67369,481009])
    ⟨p2,p2,p79,p67369,p481009,True.intro⟩ (by decide +kernel)

theorem p10240010344643 : Nat.Prime 10240010344643 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,393846551717])
    ⟨p2,p13,p393846551717,True.intro⟩ (by decide +kernel)

theorem p10240010486501 : Nat.Prime 10240010486501 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,5,13679,1497187])
    ⟨p2,p2,p5,p5,p5,p13679,p1497187,True.intro⟩ (by decide +kernel)

theorem p10240010489629 : Nat.Prime 10240010489629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,31604970647])
    ⟨p2,p2,p3,p3,p3,p3,p31604970647,True.intro⟩ (by decide +kernel)

theorem p10240010628901 : Nat.Prime 10240010628901 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,3,5,5,13,16829,156019])
    ⟨p2,p2,p3,p5,p5,p13,p16829,p156019,True.intro⟩ (by decide +kernel)

theorem p10240010947259 : Nat.Prime 10240010947259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,109,1439,32642479])
    ⟨p2,p109,p1439,p32642479,True.intro⟩ (by decide +kernel)

theorem p10240010949293 : Nat.Prime 10240010949293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3463,739244221])
    ⟨p2,p2,p3463,p739244221,True.intro⟩ (by decide +kernel)

theorem p10240010963983 : Nat.Prime 10240010963983 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,31,11689,1569961])
    ⟨p2,p3,p3,p31,p11689,p1569961,True.intro⟩ (by decide +kernel)

theorem p10240011298081 : Nat.Prime 10240011298081 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,3,3,5,89,79900213])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p89,p79900213,True.intro⟩ (by decide +kernel)

theorem p10240011299233 : Nat.Prime 10240011299233 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,3,3,11,13,41,673,9011])
    ⟨p2,p2,p2,p2,p2,p3,p3,p11,p13,p41,p673,p9011,True.intro⟩ (by decide +kernel)

theorem p10240011315797 : Nat.Prime 10240011315797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,41,67,521,1788727])
    ⟨p2,p2,p41,p67,p521,p1788727,True.intro⟩ (by decide +kernel)

theorem p10240011319229 : Nat.Prime 10240011319229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,191,409,32770553])
    ⟨p2,p2,p191,p409,p32770553,True.intro⟩ (by decide +kernel)

theorem p10240011338393 : Nat.Prime 10240011338393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,116363765209])
    ⟨p2,p2,p2,p11,p116363765209,True.intro⟩ (by decide +kernel)

theorem p10240011548839 : Nat.Prime 10240011548839 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,73,33479,77591])
    ⟨p2,p3,p3,p3,p73,p33479,p77591,True.intro⟩ (by decide +kernel)

theorem p10240011692069 : Nat.Prime 10240011692069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,67,33329,1146419])
    ⟨p2,p2,p67,p33329,p1146419,True.intro⟩ (by decide +kernel)

theorem p10240012148269 : Nat.Prime 10240012148269 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,7,70957,1718011])
    ⟨p2,p2,p3,p7,p70957,p1718011,True.intro⟩ (by decide +kernel)

theorem p10240012150829 : Nat.Prime 10240012150829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,113,5591,4052029])
    ⟨p2,p2,p113,p5591,p4052029,True.intro⟩ (by decide +kernel)

theorem p10240012150913 : Nat.Prime 10240012150913 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,17,4705887937])
    ⟨p2,p2,p2,p2,p2,p2,p2,p17,p4705887937,True.intro⟩ (by decide +kernel)

theorem p10240012202117 : Nat.Prime 10240012202117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,150588414737])
    ⟨p2,p2,p17,p150588414737,True.intro⟩ (by decide +kernel)

theorem p10240012205167 : Nat.Prime 10240012205167 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,45433,37564517])
    ⟨p2,p3,p45433,p37564517,True.intro⟩ (by decide +kernel)

theorem p10240012292813 : Nat.Prime 10240012292813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,137,3863,4837213])
    ⟨p2,p2,p137,p3863,p4837213,True.intro⟩ (by decide +kernel)

theorem p10240012469651 : Nat.Prime 10240012469651 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,204800249393])
    ⟨p2,p5,p5,p204800249393,True.intro⟩ (by decide +kernel)

theorem p10240012513163 : Nat.Prime 10240012513163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,257,1531,13012543])
    ⟨p2,p257,p1531,p13012543,True.intro⟩ (by decide +kernel)

theorem p10240012521799 : Nat.Prime 10240012521799 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,29,971,60608287])
    ⟨p2,p3,p29,p971,p60608287,True.intro⟩ (by decide +kernel)

theorem p10240012521941 : Nat.Prime 10240012521941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512000626097])
    ⟨p2,p2,p5,p512000626097,True.intro⟩ (by decide +kernel)

theorem p10240012522609 : Nat.Prime 10240012522609 :=
  prime_packet (g:=38) (width:=45) (qs:=[2,2,2,2,3,11,47,412637513])
    ⟨p2,p2,p2,p2,p3,p11,p47,p412637513,True.intro⟩ (by decide +kernel)

theorem p10240012523329 : Nat.Prime 10240012523329 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,3,7,41,929,200033])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p41,p929,p200033,True.intro⟩ (by decide +kernel)

theorem p10240012524109 : Nat.Prime 10240012524109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3001,284350009])
    ⟨p2,p2,p3,p3001,p284350009,True.intro⟩ (by decide +kernel)

theorem p10240012526693 : Nat.Prime 10240012526693 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,31,37,1889,90887])
    ⟨p2,p2,p13,p31,p37,p1889,p90887,True.intro⟩ (by decide +kernel)

theorem p10240012530929 : Nat.Prime 10240012530929 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640000783183])
    ⟨p2,p2,p2,p2,p640000783183,True.intro⟩ (by decide +kernel)

theorem p10240012551169 : Nat.Prime 10240012551169 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,3,3,1111112473])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p1111112473,True.intro⟩ (by decide +kernel)

theorem p10240012618481 : Nat.Prime 10240012618481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,17,7529421043])
    ⟨p2,p2,p2,p2,p5,p17,p7529421043,True.intro⟩ (by decide +kernel)

theorem p10240012711447 : Nat.Prime 10240012711447 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,7,107,325513787])
    ⟨p2,p3,p7,p7,p107,p325513787,True.intro⟩ (by decide +kernel)

theorem p10240012719367 : Nat.Prime 10240012719367 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,6091,280195171])
    ⟨p2,p3,p6091,p280195171,True.intro⟩ (by decide +kernel)

theorem p10240012727279 : Nat.Prime 10240012727279 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5120006363639])
    ⟨p2,p5120006363639,True.intro⟩ (by decide +kernel)

theorem p10240012861411 : Nat.Prime 10240012861411 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,17,131,153270661])
    ⟨p2,p3,p5,p17,p131,p153270661,True.intro⟩ (by decide +kernel)

theorem p10240012894967 : Nat.Prime 10240012894967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,103,743,66902827])
    ⟨p2,p103,p743,p66902827,True.intro⟩ (by decide +kernel)

theorem p10240012901441 : Nat.Prime 10240012901441 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,2,5,7,4571434331])
    ⟨p2,p2,p2,p2,p2,p2,p5,p7,p4571434331,True.intro⟩ (by decide +kernel)

theorem p10240012912709 : Nat.Prime 10240012912709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,47,54468153791])
    ⟨p2,p2,p47,p54468153791,True.intro⟩ (by decide +kernel)

theorem p10240012926491 : Nat.Prime 10240012926491 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024001292649])
    ⟨p2,p5,p1024001292649,True.intro⟩ (by decide +kernel)

theorem p10240012931227 : Nat.Prime 10240012931227 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,13,47,487,5735603])
    ⟨p2,p3,p13,p47,p487,p5735603,True.intro⟩ (by decide +kernel)

theorem p10240012977323 : Nat.Prime 10240012977323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,61,4417606979])
    ⟨p2,p19,p61,p4417606979,True.intro⟩ (by decide +kernel)

theorem p10240012983503 : Nat.Prime 10240012983503 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,131,39084019021])
    ⟨p2,p131,p39084019021,True.intro⟩ (by decide +kernel)

theorem p10240013029261 : Nat.Prime 10240013029261 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,7,7,3482997629])
    ⟨p2,p2,p3,p5,p7,p7,p3482997629,True.intro⟩ (by decide +kernel)

theorem p10240013051153 : Nat.Prime 10240013051153 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640000815697])
    ⟨p2,p2,p2,p2,p640000815697,True.intro⟩ (by decide +kernel)

theorem p10240013121997 : Nat.Prime 10240013121997 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,121904918119])
    ⟨p2,p2,p3,p7,p121904918119,True.intro⟩ (by decide +kernel)

theorem p10240013212631 : Nat.Prime 10240013212631 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,17,17,137,25863191])
    ⟨p2,p5,p17,p17,p137,p25863191,True.intro⟩ (by decide +kernel)

theorem p10240013355001 : Nat.Prime 10240013355001 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,5,5,5,5,11,13,13,157,2339])
    ⟨p2,p2,p2,p3,p5,p5,p5,p5,p11,p13,p13,p157,p2339,True.intro⟩ (by decide +kernel)

theorem p10240013357641 : Nat.Prime 10240013357641 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,3,3,5,11,17,152109527])
    ⟨p2,p2,p2,p3,p3,p5,p11,p17,p152109527,True.intro⟩ (by decide +kernel)

theorem p10240013409049 : Nat.Prime 10240013409049 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,3,17,8366024027])
    ⟨p2,p2,p2,p3,p3,p17,p8366024027,True.intro⟩ (by decide +kernel)

theorem p10240013476411 : Nat.Prime 10240013476411 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,5,341333782547])
    ⟨p2,p3,p5,p341333782547,True.intro⟩ (by decide +kernel)

theorem p10240013497111 : Nat.Prime 10240013497111 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,43,113,70247743])
    ⟨p2,p3,p5,p43,p113,p70247743,True.intro⟩ (by decide +kernel)

theorem p10240013497211 : Nat.Prime 10240013497211 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,7,7,17,15241,80657])
    ⟨p2,p5,p7,p7,p17,p15241,p80657,True.intro⟩ (by decide +kernel)

theorem p10240013499701 : Nat.Prime 10240013499701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,5347,19150951])
    ⟨p2,p2,p5,p5,p5347,p19150951,True.intro⟩ (by decide +kernel)

theorem p10240013505419 : Nat.Prime 10240013505419 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,643,7962685463])
    ⟨p2,p643,p7962685463,True.intro⟩ (by decide +kernel)

theorem p10240013508047 : Nat.Prime 10240013508047 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,241,3034977329])
    ⟨p2,p7,p241,p3034977329,True.intro⟩ (by decide +kernel)

theorem p10240013517857 : Nat.Prime 10240013517857 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,320000422433])
    ⟨p2,p2,p2,p2,p2,p320000422433,True.intro⟩ (by decide +kernel)

theorem p10240013524627 : Nat.Prime 10240013524627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,168151,3383207])
    ⟨p2,p3,p3,p168151,p3383207,True.intro⟩ (by decide +kernel)

theorem p10240013543257 : Nat.Prime 10240013543257 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,7,19,263,4065937])
    ⟨p2,p2,p2,p3,p3,p7,p19,p263,p4065937,True.intro⟩ (by decide +kernel)

theorem p10240013577043 : Nat.Prime 10240013577043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,17,33464096657])
    ⟨p2,p3,p3,p17,p33464096657,True.intro⟩ (by decide +kernel)

theorem p10240013618531 : Nat.Prime 10240013618531 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,211,4853087023])
    ⟨p2,p5,p211,p4853087023,True.intro⟩ (by decide +kernel)

theorem p10240013619607 : Nat.Prime 10240013619607 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,787,2168575523])
    ⟨p2,p3,p787,p2168575523,True.intro⟩ (by decide +kernel)

theorem p10240013636231 : Nat.Prime 10240013636231 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,7,306883,476683])
    ⟨p2,p5,p7,p306883,p476683,True.intro⟩ (by decide +kernel)

theorem p10240013693977 : Nat.Prime 10240013693977 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,11,38787930659])
    ⟨p2,p2,p2,p3,p11,p38787930659,True.intro⟩ (by decide +kernel)

theorem p10240013757619 : Nat.Prime 10240013757619 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,1951,2411,120941])
    ⟨p2,p3,p3,p1951,p2411,p120941,True.intro⟩ (by decide +kernel)

theorem p10240013814517 : Nat.Prime 10240013814517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,479,65981171])
    ⟨p2,p2,p3,p3,p3,p3,p479,p65981171,True.intro⟩ (by decide +kernel)

theorem p10240013841721 : Nat.Prime 10240013841721 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,13,13,677,745837])
    ⟨p2,p2,p2,p3,p5,p13,p13,p677,p745837,True.intro⟩ (by decide +kernel)

theorem p10240013868299 : Nat.Prime 10240013868299 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,787,1483,4386869])
    ⟨p2,p787,p1483,p4386869,True.intro⟩ (by decide +kernel)

theorem p10240013869159 : Nat.Prime 10240013869159 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,47,36312105919])
    ⟨p2,p3,p47,p36312105919,True.intro⟩ (by decide +kernel)

theorem p10240013869171 : Nat.Prime 10240013869171 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,17,3331,6027757])
    ⟨p2,p3,p5,p17,p3331,p6027757,True.intro⟩ (by decide +kernel)

theorem p10240013889953 : Nat.Prime 10240013889953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,7,11,163,25496011])
    ⟨p2,p2,p2,p2,p2,p7,p11,p163,p25496011,True.intro⟩ (by decide +kernel)

theorem p10240013956621 : Nat.Prime 10240013956621 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,7,19,1951,657719])
    ⟨p2,p2,p3,p5,p7,p19,p1951,p657719,True.intro⟩ (by decide +kernel)

theorem p10240014008327 : Nat.Prime 10240014008327 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,23,137,1624883213])
    ⟨p2,p23,p137,p1624883213,True.intro⟩ (by decide +kernel)

theorem p10240014153311 : Nat.Prime 10240014153311 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,3307,309646633])
    ⟨p2,p5,p3307,p309646633,True.intro⟩ (by decide +kernel)

theorem p10240014241321 : Nat.Prime 10240014241321 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,85333452011])
    ⟨p2,p2,p2,p3,p5,p85333452011,True.intro⟩ (by decide +kernel)

theorem p10240014254137 : Nat.Prime 10240014254137 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,31,13763460019])
    ⟨p2,p2,p2,p3,p31,p13763460019,True.intro⟩ (by decide +kernel)

theorem p10240014329183 : Nat.Prime 10240014329183 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,430841,1080341])
    ⟨p2,p11,p430841,p1080341,True.intro⟩ (by decide +kernel)

theorem p10240014329327 : Nat.Prime 10240014329327 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,17,17,61,290430947])
    ⟨p2,p17,p17,p61,p290430947,True.intro⟩ (by decide +kernel)

theorem p10240014331031 : Nat.Prime 10240014331031 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,11,79,163,643,11243])
    ⟨p2,p5,p11,p79,p163,p643,p11243,True.intro⟩ (by decide +kernel)

theorem p10240014383447 : Nat.Prime 10240014383447 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120007191723])
    ⟨p2,p5120007191723,True.intro⟩ (by decide +kernel)

theorem p10240014417379 : Nat.Prime 10240014417379 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,353,1019,4744609])
    ⟨p2,p3,p353,p1019,p4744609,True.intro⟩ (by decide +kernel)

theorem p10240014463391 : Nat.Prime 10240014463391 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,6761,151457099])
    ⟨p2,p5,p6761,p151457099,True.intro⟩ (by decide +kernel)

theorem p10240014468269 : Nat.Prime 10240014468269 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,13,53,3715535003])
    ⟨p2,p2,p13,p53,p3715535003,True.intro⟩ (by decide +kernel)

theorem p10240014472253 : Nat.Prime 10240014472253 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,31,82580761873])
    ⟨p2,p2,p31,p82580761873,True.intro⟩ (by decide +kernel)

theorem p10240014605501 : Nat.Prime 10240014605501 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,5,37,227,1069,2281])
    ⟨p2,p2,p5,p5,p5,p37,p227,p1069,p2281,True.intro⟩ (by decide +kernel)

theorem p10240014700889 : Nat.Prime 10240014700889 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,19,1303,7386089])
    ⟨p2,p2,p2,p7,p19,p1303,p7386089,True.intro⟩ (by decide +kernel)

theorem p10240014721943 : Nat.Prime 10240014721943 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,67,135461,564133])
    ⟨p2,p67,p135461,p564133,True.intro⟩ (by decide +kernel)

theorem p10240014776291 : Nat.Prime 10240014776291 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,13,13,17,239,911,1637])
    ⟨p2,p5,p13,p13,p17,p239,p911,p1637,True.intro⟩ (by decide +kernel)

theorem p10240014789101 : Nat.Prime 10240014789101 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,102400147891])
    ⟨p2,p2,p5,p5,p102400147891,True.intro⟩ (by decide +kernel)

theorem p10240014792127 : Nat.Prime 10240014792127 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,19,1447,8868071])
    ⟨p2,p3,p7,p19,p1447,p8868071,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

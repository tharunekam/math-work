import AllSquareTriples
import TripleFullP000
import TripleFullP105
import TripleFullP037
import TripleFullP084
import TripleFullP098
import TripleFullP002
import TripleFullP103
import TripleFullP131
import TripleFullP036
import TripleFullP063
import TripleFullP004
import TripleFullP112
import TripleFullP134
import TripleFullP137
import TripleFullP100
import TripleFullP001
import TripleFullP041
import TripleFullP043
import TripleFullP080
import TripleFullP039
import TripleFullP120
import TripleFullP118
import TripleFullP107
import TripleFullP121
import TripleFullP016
import TripleFullP081
import TripleFullP074
import TripleFullP113
import TripleFullP008
import TripleFullP022
import TripleFullP104
import TripleFullP073
import TripleFullP122
import TripleFullP124
import TripleFullP021
import TripleFullP139
import TripleFullP128
import TripleFullP079
import TripleFullP138
import TripleFullP014
import TripleFullP110
import TripleFullP038
import TripleFullP140
import TripleFullP136
import TripleFullP006
import TripleFullP117
import TripleFullP108
import TripleFullP071
import TripleFullP127
import TripleFullP066
import TripleFullP133
import TripleFullP132
import TripleFullP126
import TripleFullP005
import TripleFullP125
import TripleFullP032
import TripleFullP045
import TripleFullP025
import TripleFullP062
import TripleFullP003
import TripleFullP092
import TripleFullP044
import TripleFullP048
import TripleFullP009
import TripleFullP053
import TripleFullP011
import TripleFullP007
import TripleFullP033
import TripleFullP106
import TripleFullP059
import TripleFullP114
import TripleFullP087
import TripleFullP069
import TripleFullP030
import TripleFullP070
import TripleFullP050
import TripleFullP054
import TripleFullP130
import TripleFullP013
import TripleFullP031
import TripleFullP119
import TripleFullP012
import TripleFullP049

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240441603151 : Nat.Prime 10240441603151 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,5,11,127,146606179])
    ⟨p2,p5,p5,p11,p127,p146606179,True.intro⟩ (by decide +kernel)

theorem p10240441603177 : Nat.Prime 10240441603177 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,3,76819,5554421])
    ⟨p2,p2,p2,p3,p76819,p5554421,True.intro⟩ (by decide +kernel)

theorem p10240441603237 : Nat.Prime 10240441603237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,13,487,44930771])
    ⟨p2,p2,p3,p3,p13,p487,p44930771,True.intro⟩ (by decide +kernel)

theorem p10240441603499 : Nat.Prime 10240441603499 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,41,1237,100956697])
    ⟨p2,p41,p1237,p100956697,True.intro⟩ (by decide +kernel)

theorem p10240441603633 : Nat.Prime 10240441603633 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,71114177803])
    ⟨p2,p2,p2,p2,p3,p3,p71114177803,True.intro⟩ (by decide +kernel)

theorem p10240441603663 : Nat.Prime 10240441603663 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,41,69661,597577])
    ⟨p2,p3,p41,p69661,p597577,True.intro⟩ (by decide +kernel)

theorem p10240441603747 : Nat.Prime 10240441603747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,2857,597388963])
    ⟨p2,p3,p2857,p597388963,True.intro⟩ (by decide +kernel)

theorem p10240441603759 : Nat.Prime 10240441603759 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,189637807477])
    ⟨p2,p3,p3,p3,p189637807477,True.intro⟩ (by decide +kernel)

theorem p10240441603781 : Nat.Prime 10240441603781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512022080189])
    ⟨p2,p2,p5,p512022080189,True.intro⟩ (by decide +kernel)

theorem p10240441603811 : Nat.Prime 10240441603811 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,5,11,23,73,55446649])
    ⟨p2,p5,p11,p23,p73,p55446649,True.intro⟩ (by decide +kernel)

theorem p10240441603939 : Nat.Prime 10240441603939 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,7,13,47,113,337,499])
    ⟨p2,p3,p3,p7,p7,p13,p47,p113,p337,p499,True.intro⟩ (by decide +kernel)

theorem p10240441604033 : Nat.Prime 10240441604033 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,47,59,577,100003])
    ⟨p2,p2,p2,p2,p2,p2,p47,p59,p577,p100003,True.intro⟩ (by decide +kernel)

theorem p10240441604093 : Nat.Prime 10240441604093 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,115321,3171409])
    ⟨p2,p2,p7,p115321,p3171409,True.intro⟩ (by decide +kernel)

theorem p10240441604161 : Nat.Prime 10240441604161 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,2,2,3,5,263,467,86851])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p263,p467,p86851,True.intro⟩ (by decide +kernel)

theorem p10240441604221 : Nat.Prime 10240441604221 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,47,3631362271])
    ⟨p2,p2,p3,p5,p47,p3631362271,True.intro⟩ (by decide +kernel)

theorem p10240441604227 : Nat.Prime 10240441604227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,283,2010294779])
    ⟨p2,p3,p3,p283,p2010294779,True.intro⟩ (by decide +kernel)

theorem p10240441604257 : Nat.Prime 10240441604257 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,523,203960357])
    ⟨p2,p2,p2,p2,p2,p3,p523,p203960357,True.intro⟩ (by decide +kernel)

theorem p10240441604287 : Nat.Prime 10240441604287 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,383,4456240907])
    ⟨p2,p3,p383,p4456240907,True.intro⟩ (by decide +kernel)

theorem p10240441604303 : Nat.Prime 10240441604303 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,13,14897,3777013])
    ⟨p2,p7,p13,p14897,p3777013,True.intro⟩ (by decide +kernel)

theorem p10240441604381 : Nat.Prime 10240441604381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,13,3029716451])
    ⟨p2,p2,p5,p13,p13,p3029716451,True.intro⟩ (by decide +kernel)

theorem p10240441604411 : Nat.Prime 10240441604411 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,191,3257,1646143])
    ⟨p2,p5,p191,p3257,p1646143,True.intro⟩ (by decide +kernel)

theorem p10240441604417 : Nat.Prime 10240441604417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,233,686724893])
    ⟨p2,p2,p2,p2,p2,p2,p233,p686724893,True.intro⟩ (by decide +kernel)

theorem p10240441604429 : Nat.Prime 10240441604429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,373,5927,23633])
    ⟨p2,p2,p7,p7,p373,p5927,p23633,True.intro⟩ (by decide +kernel)

theorem p10240441604479 : Nat.Prime 10240441604479 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,19,239,125283731])
    ⟨p2,p3,p3,p19,p239,p125283731,True.intro⟩ (by decide +kernel)

theorem p10240441604483 : Nat.Prime 10240441604483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,41,84811,1472491])
    ⟨p2,p41,p84811,p1472491,True.intro⟩ (by decide +kernel)

theorem p10240441604527 : Nat.Prime 10240441604527 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,7,7,4975919147])
    ⟨p2,p3,p7,p7,p7,p4975919147,True.intro⟩ (by decide +kernel)

theorem p10240441604567 : Nat.Prime 10240441604567 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,599,8547947917])
    ⟨p2,p599,p8547947917,True.intro⟩ (by decide +kernel)

theorem p10240441604581 : Nat.Prime 10240441604581 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,5,11,29,535028297])
    ⟨p2,p2,p3,p5,p11,p29,p535028297,True.intro⟩ (by decide +kernel)

theorem p10240441604593 : Nat.Prime 10240441604593 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,19,23,37,569,23189])
    ⟨p2,p2,p2,p2,p3,p19,p23,p37,p569,p23189,True.intro⟩ (by decide +kernel)

theorem p10240441604621 : Nat.Prime 10240441604621 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,512022080231])
    ⟨p2,p2,p5,p512022080231,True.intro⟩ (by decide +kernel)

theorem p10240441604633 : Nat.Prime 10240441604633 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280055200579])
    ⟨p2,p2,p2,p1280055200579,True.intro⟩ (by decide +kernel)

theorem p10240441604641 : Nat.Prime 10240441604641 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,3,5,13,17,139,181,1279])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p13,p17,p139,p181,p1279,True.intro⟩ (by decide +kernel)

theorem p10240441604677 : Nat.Prime 10240441604677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,31606301249])
    ⟨p2,p2,p3,p3,p3,p3,p31606301249,True.intro⟩ (by decide +kernel)

theorem p10240441604689 : Nat.Prime 10240441604689 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,70481,3026951])
    ⟨p2,p2,p2,p2,p3,p70481,p3026951,True.intro⟩ (by decide +kernel)

theorem p10240441604711 : Nat.Prime 10240441604711 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,1024044160471])
    ⟨p2,p5,p1024044160471,True.intro⟩ (by decide +kernel)

theorem p10240441604747 : Nat.Prime 10240441604747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,12421,412222913])
    ⟨p2,p12421,p412222913,True.intro⟩ (by decide +kernel)

theorem p10240441604749 : Nat.Prime 10240441604749 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,81847,3475469])
    ⟨p2,p2,p3,p3,p81847,p3475469,True.intro⟩ (by decide +kernel)

theorem p10240455281963 : Nat.Prime 10240455281963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,139,227,1663,97579])
    ⟨p2,p139,p227,p1663,p97579,True.intro⟩ (by decide +kernel)

theorem p10240455534103 : Nat.Prime 10240455534103 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568914196339])
    ⟨p2,p3,p3,p568914196339,True.intro⟩ (by decide +kernel)

theorem p10240457339599 : Nat.Prime 10240457339599 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706742889933])
    ⟨p2,p3,p1706742889933,True.intro⟩ (by decide +kernel)

theorem p10240457711593 : Nat.Prime 10240457711593 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,426685737983])
    ⟨p2,p2,p2,p3,p426685737983,True.intro⟩ (by decide +kernel)

theorem p10240460863517 : Nat.Prime 10240460863517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,4969,39632107])
    ⟨p2,p2,p13,p4969,p39632107,True.intro⟩ (by decide +kernel)

theorem p10240467987643 : Nat.Prime 10240467987643 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1069,1596580603])
    ⟨p2,p3,p1069,p1596580603,True.intro⟩ (by decide +kernel)

theorem p10240472669939 : Nat.Prime 10240472669939 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,7,419,249390499])
    ⟨p2,p7,p7,p419,p249390499,True.intro⟩ (by decide +kernel)

theorem p10240472816641 : Nat.Prime 10240472816641 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,3,3,5,11,17,1188409])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p11,p17,p1188409,True.intro⟩ (by decide +kernel)

theorem p10240472892043 : Nat.Prime 10240472892043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,29,19617764161])
    ⟨p2,p3,p3,p29,p19617764161,True.intro⟩ (by decide +kernel)

theorem p10240473013429 : Nat.Prime 10240473013429 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,7,7,43,509,795713])
    ⟨p2,p2,p3,p7,p7,p43,p509,p795713,True.intro⟩ (by decide +kernel)

theorem p10240473494117 : Nat.Prime 10240473494117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,134743072291])
    ⟨p2,p2,p19,p134743072291,True.intro⟩ (by decide +kernel)

theorem p10240473661729 : Nat.Prime 10240473661729 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,2,3,106671600643])
    ⟨p2,p2,p2,p2,p2,p3,p106671600643,True.intro⟩ (by decide +kernel)

theorem p10240473845489 : Nat.Prime 10240473845489 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,41,15610478423])
    ⟨p2,p2,p2,p2,p41,p15610478423,True.intro⟩ (by decide +kernel)

theorem p10240473990629 : Nat.Prime 10240473990629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,41,607,3673,4001])
    ⟨p2,p2,p7,p41,p607,p3673,p4001,True.intro⟩ (by decide +kernel)

theorem p10240474819649 : Nat.Prime 10240474819649 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,2,17,31,41,109,67939])
    ⟨p2,p2,p2,p2,p2,p2,p17,p31,p41,p109,p67939,True.intro⟩ (by decide +kernel)

theorem p10240475163091 : Nat.Prime 10240475163091 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,29,11770661107])
    ⟨p2,p3,p5,p29,p11770661107,True.intro⟩ (by decide +kernel)

theorem p10240475174089 : Nat.Prime 10240475174089 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,59,51769,139697])
    ⟨p2,p2,p2,p3,p59,p51769,p139697,True.intro⟩ (by decide +kernel)

theorem p10240475175631 : Nat.Prime 10240475175631 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,7,29947,542783])
    ⟨p2,p3,p3,p5,p7,p29947,p542783,True.intro⟩ (by decide +kernel)

theorem p10240475190149 : Nat.Prime 10240475190149 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,2347,155829253])
    ⟨p2,p2,p7,p2347,p155829253,True.intro⟩ (by decide +kernel)

theorem p10240475191889 : Nat.Prime 10240475191889 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640029699493])
    ⟨p2,p2,p2,p2,p640029699493,True.intro⟩ (by decide +kernel)

theorem p10240475216221 : Nat.Prime 10240475216221 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,3,3,5,1069,17739797])
    ⟨p2,p2,p3,p3,p3,p5,p1069,p17739797,True.intro⟩ (by decide +kernel)

theorem p10240475237969 : Nat.Prime 10240475237969 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,29,129893,169909])
    ⟨p2,p2,p2,p2,p29,p129893,p169909,True.intro⟩ (by decide +kernel)

theorem p10240475502791 : Nat.Prime 10240475502791 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,13,41,7703,249421])
    ⟨p2,p5,p13,p41,p7703,p249421,True.intro⟩ (by decide +kernel)

theorem p10240476165329 : Nat.Prime 10240476165329 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,43,61,61,431,9281])
    ⟨p2,p2,p2,p2,p43,p61,p61,p431,p9281,True.intro⟩ (by decide +kernel)

theorem p10240476171251 : Nat.Prime 10240476171251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,5,5,13,17,37,71,103,137])
    ⟨p2,p5,p5,p5,p5,p13,p17,p37,p71,p103,p137,True.intro⟩ (by decide +kernel)

theorem p10240477052243 : Nat.Prime 10240477052243 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,4241,9293,129917])
    ⟨p2,p4241,p9293,p129917,True.intro⟩ (by decide +kernel)

theorem p10240477370041 : Nat.Prime 10240477370041 :=
  prime_packet (g:=33) (width:=45) (qs:=[2,2,2,3,5,19,4491437443])
    ⟨p2,p2,p2,p3,p5,p19,p4491437443,True.intro⟩ (by decide +kernel)

theorem p10240478147869 : Nat.Prime 10240478147869 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,3,1201,710552189])
    ⟨p2,p2,p3,p1201,p710552189,True.intro⟩ (by decide +kernel)

theorem p10240478344211 : Nat.Prime 10240478344211 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,3361,5471,55691])
    ⟨p2,p5,p3361,p5471,p55691,True.intro⟩ (by decide +kernel)

theorem p10240478344643 : Nat.Prime 10240478344643 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,13,13,4328181887])
    ⟨p2,p7,p13,p13,p4328181887,True.intro⟩ (by decide +kernel)

theorem p10240478351911 : Nat.Prime 10240478351911 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,3,5,691,164664389])
    ⟨p2,p3,p3,p5,p691,p164664389,True.intro⟩ (by decide +kernel)

theorem p10240479461483 : Nat.Prime 10240479461483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,103,121507,409121])
    ⟨p2,p103,p121507,p409121,True.intro⟩ (by decide +kernel)

theorem p10240479633347 : Nat.Prime 10240479633347 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,89,229,3041,82613])
    ⟨p2,p89,p229,p3041,p82613,True.intro⟩ (by decide +kernel)

theorem p10240479639227 : Nat.Prime 10240479639227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,6163,830803151])
    ⟨p2,p6163,p830803151,True.intro⟩ (by decide +kernel)

theorem p10240479682571 : Nat.Prime 10240479682571 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,577,1774779841])
    ⟨p2,p5,p577,p1774779841,True.intro⟩ (by decide +kernel)

theorem p10240479840373 : Nat.Prime 10240479840373 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,853373320031])
    ⟨p2,p2,p3,p853373320031,True.intro⟩ (by decide +kernel)

theorem p10240480806349 : Nat.Prime 10240480806349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,82189,798697])
    ⟨p2,p2,p3,p13,p82189,p798697,True.intro⟩ (by decide +kernel)

theorem p10240481488949 : Nat.Prime 10240481488949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,443,677,8536267])
    ⟨p2,p2,p443,p677,p8536267,True.intro⟩ (by decide +kernel)

theorem p10240481499701 : Nat.Prime 10240481499701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,47,2178825851])
    ⟨p2,p2,p5,p5,p47,p2178825851,True.intro⟩ (by decide +kernel)

theorem p10240481543069 : Nat.Prime 10240481543069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365731483681])
    ⟨p2,p2,p7,p365731483681,True.intro⟩ (by decide +kernel)

theorem p10240481727659 : Nat.Prime 10240481727659 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,13,52709,1067491])
    ⟨p2,p7,p13,p52709,p1067491,True.intro⟩ (by decide +kernel)

theorem p10240481868779 : Nat.Prime 10240481868779 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,41,43961,405827])
    ⟨p2,p7,p41,p43961,p405827,True.intro⟩ (by decide +kernel)

theorem p10240481868821 : Nat.Prime 10240481868821 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,7,163,409,1097189])
    ⟨p2,p2,p5,p7,p163,p409,p1097189,True.intro⟩ (by decide +kernel)

theorem p10240481869957 : Nat.Prime 10240481869957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,13,17,23,277,202031])
    ⟨p2,p2,p3,p3,p13,p17,p23,p277,p202031,True.intro⟩ (by decide +kernel)

theorem p10240481875541 : Nat.Prime 10240481875541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,37,1976927003])
    ⟨p2,p2,p5,p7,p37,p1976927003,True.intro⟩ (by decide +kernel)

theorem p10240481897017 : Nat.Prime 10240481897017 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,397,563,272717])
    ⟨p2,p2,p2,p3,p7,p397,p563,p272717,True.intro⟩ (by decide +kernel)

theorem p10240481989753 : Nat.Prime 10240481989753 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,60955249939])
    ⟨p2,p2,p2,p3,p7,p60955249939,True.intro⟩ (by decide +kernel)

theorem p10240482382861 : Nat.Prime 10240482382861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,170674706381])
    ⟨p2,p2,p3,p5,p170674706381,True.intro⟩ (by decide +kernel)

theorem p10240482700837 : Nat.Prime 10240482700837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,59,71,683,11047])
    ⟨p2,p2,p3,p3,p3,p3,p59,p71,p683,p11047,True.intro⟩ (by decide +kernel)

theorem p10240482825259 : Nat.Prime 10240482825259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,2287,106611727])
    ⟨p2,p3,p7,p2287,p106611727,True.intro⟩ (by decide +kernel)

theorem p10240485028759 : Nat.Prime 10240485028759 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568915834931])
    ⟨p2,p3,p3,p568915834931,True.intro⟩ (by decide +kernel)

theorem p10240485041951 : Nat.Prime 10240485041951 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,5,204809700839])
    ⟨p2,p5,p5,p204809700839,True.intro⟩ (by decide +kernel)

theorem p10240485163399 : Nat.Prime 10240485163399 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,3,7,9030410197])
    ⟨p2,p3,p3,p3,p3,p7,p9030410197,True.intro⟩ (by decide +kernel)

theorem p10240485372643 : Nat.Prime 10240485372643 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,2083,2711,43177])
    ⟨p2,p3,p7,p2083,p2711,p43177,True.intro⟩ (by decide +kernel)

theorem p10240488173761 : Nat.Prime 10240488173761 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,2,2,3,5,13,17,997,48413])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p13,p17,p997,p48413,True.intro⟩ (by decide +kernel)

theorem p10240494277841 : Nat.Prime 10240494277841 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,1381,92690933])
    ⟨p2,p2,p2,p2,p5,p1381,p92690933,True.intro⟩ (by decide +kernel)

theorem p10240494331681 : Nat.Prime 10240494331681 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,3,3,5,2370484799])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p2370484799,True.intro⟩ (by decide +kernel)

theorem p10240494897181 : Nat.Prime 10240494897181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,399149,427597])
    ⟨p2,p2,p3,p5,p399149,p427597,True.intro⟩ (by decide +kernel)

theorem p10240494938651 : Nat.Prime 10240494938651 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,109,10139,185323])
    ⟨p2,p5,p5,p109,p10139,p185323,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

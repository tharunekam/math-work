import AllSquareTriples
import TripleFullP000
import TripleFullP029
import TripleFullP046
import TripleFullP103
import TripleFullP088
import TripleFullP081
import TripleFullP109
import TripleFullP113
import TripleFullP047
import TripleFullP115
import TripleFullP076
import TripleFullP016
import TripleFullP025
import TripleFullP073
import TripleFullP023
import TripleFullP058
import TripleFullP061
import TripleFullP117
import TripleFullP066
import TripleFullP090
import TripleFullP063
import TripleFullP114
import TripleFullP001
import TripleFullP051
import TripleFullP065
import TripleFullP110
import TripleFullP121
import TripleFullP052
import TripleFullP009
import TripleFullP006
import TripleFullP032
import TripleFullP053
import TripleFullP101
import TripleFullP021
import TripleFullP031
import TripleFullP026
import TripleFullP085
import TripleFullP097
import TripleFullP112
import TripleFullP125
import TripleFullP072
import TripleFullP019
import TripleFullP038
import TripleFullP060
import TripleFullP083
import TripleFullP064
import TripleFullP003
import TripleFullP030
import TripleFullP004
import TripleFullP017
import TripleFullP092
import TripleFullP087
import TripleFullP033
import TripleFullP074
import TripleFullP042
import TripleFullP002
import TripleFullP082
import TripleFullP094
import TripleFullP078
import TripleFullP075
import TripleFullP118
import TripleFullP100
import TripleFullP059
import TripleFullP120
import TripleFullP126
import TripleFullP111
import TripleFullP011
import TripleFullP122
import TripleFullP034
import TripleFullP077

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p24381362717 : Nat.Prime 24381362717 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,42101,144779])
    ⟨p2,p2,p42101,p144779,True.intro⟩ (by decide +kernel)

theorem p24381363133 : Nat.Prime 24381363133 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2,3,3,7,96751441])
    ⟨p2,p2,p3,p3,p7,p96751441,True.intro⟩ (by decide +kernel)

theorem p24381719707 : Nat.Prime 24381719707 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,443,9172957])
    ⟨p2,p3,p443,p9172957,True.intro⟩ (by decide +kernel)

theorem p24381729397 : Nat.Prime 24381729397 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,3,173,3914857])
    ⟨p2,p2,p3,p3,p173,p3914857,True.intro⟩ (by decide +kernel)

theorem p24381729521 : Nat.Prime 24381729521 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,2,5,304771619])
    ⟨p2,p2,p2,p2,p5,p304771619,True.intro⟩ (by decide +kernel)

theorem p24497647957 : Nat.Prime 24497647957 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,3,680490221])
    ⟨p2,p2,p3,p3,p680490221,True.intro⟩ (by decide +kernel)

theorem p24734716847 : Nat.Prime 24734716847 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,7,103,107,160309])
    ⟨p2,p7,p103,p107,p160309,True.intro⟩ (by decide +kernel)

theorem p24854829121 : Nat.Prime 24854829121 :=
  prime_packet (g:=14) (width:=36) (qs:=[2,2,2,2,2,2,3,3,5,11,53,113,131])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p11,p53,p113,p131,True.intro⟩ (by decide +kernel)

theorem p24855387433 : Nat.Prime 24855387433 :=
  prime_packet (g:=13) (width:=36) (qs:=[2,2,2,3,1035641143])
    ⟨p2,p2,p2,p3,p1035641143,True.intro⟩ (by decide +kernel)

theorem p24976117211 : Nat.Prime 24976117211 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,5,11,109,2083079])
    ⟨p2,p5,p11,p109,p2083079,True.intro⟩ (by decide +kernel)

theorem p24976218233 : Nat.Prime 24976218233 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,7,14323,31139])
    ⟨p2,p2,p2,p7,p14323,p31139,True.intro⟩ (by decide +kernel)

theorem p25098551531 : Nat.Prime 25098551531 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,5,13,127,1520203])
    ⟨p2,p5,p13,p127,p1520203,True.intro⟩ (by decide +kernel)

theorem p25098839179 : Nat.Prime 25098839179 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,7,151,151,26209])
    ⟨p2,p3,p7,p151,p151,p26209,True.intro⟩ (by decide +kernel)

theorem p25222195057 : Nat.Prime 25222195057 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2,2,2,3,29,47,385519])
    ⟨p2,p2,p2,p2,p3,p29,p47,p385519,True.intro⟩ (by decide +kernel)

theorem p25222945777 : Nat.Prime 25222945777 :=
  prime_packet (g:=11) (width:=36) (qs:=[2,2,2,2,3,7,151,497141])
    ⟨p2,p2,p2,p2,p3,p7,p151,p497141,True.intro⟩ (by decide +kernel)

theorem p25346961599 : Nat.Prime 25346961599 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,7,1810497257])
    ⟨p2,p7,p1810497257,True.intro⟩ (by decide +kernel)

theorem p25473926381 : Nat.Prime 25473926381 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,5,7,227,801571])
    ⟨p2,p2,p5,p7,p227,p801571,True.intro⟩ (by decide +kernel)

theorem p25473926383 : Nat.Prime 25473926383 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,337,12598381])
    ⟨p2,p3,p337,p12598381,True.intro⟩ (by decide +kernel)

theorem p25600799449 : Nat.Prime 25600799449 :=
  prime_packet (g:=17) (width:=36) (qs:=[2,2,2,3,3,7,89,570733])
    ⟨p2,p2,p2,p3,p3,p7,p89,p570733,True.intro⟩ (by decide +kernel)

theorem p25859021911 : Nat.Prime 25859021911 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,5,861967397])
    ⟨p2,p3,p5,p861967397,True.intro⟩ (by decide +kernel)

theorem p25859894869 : Nat.Prime 25859894869 :=
  prime_packet (g:=6) (width:=36) (qs:=[2,2,3,3,3,1117,214363])
    ⟨p2,p2,p3,p3,p3,p1117,p214363,True.intro⟩ (by decide +kernel)

theorem p26123222681 : Nat.Prime 26123222681 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,5,937,696991])
    ⟨p2,p2,p2,p5,p937,p696991,True.intro⟩ (by decide +kernel)

theorem p26256356771 : Nat.Prime 26256356771 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,5,7,375090811])
    ⟨p2,p5,p7,p375090811,True.intro⟩ (by decide +kernel)

theorem p26256459487 : Nat.Prime 26256459487 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,4376076581])
    ⟨p2,p3,p4376076581,True.intro⟩ (by decide +kernel)

theorem p26256938129 : Nat.Prime 26256938129 :=
  prime_packet (g:=6) (width:=36) (qs:=[2,2,2,2,19,373,231559])
    ⟨p2,p2,p2,p2,p19,p373,p231559,True.intro⟩ (by decide +kernel)

theorem p26257542277 : Nat.Prime 26257542277 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,7,7591,41179])
    ⟨p2,p2,p3,p7,p7591,p41179,True.intro⟩ (by decide +kernel)

theorem p26392195579 : Nat.Prime 26392195579 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,7,628385609])
    ⟨p2,p3,p7,p628385609,True.intro⟩ (by decide +kernel)

theorem p26392591321 : Nat.Prime 26392591321 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,2,2,3,5,283,777167])
    ⟨p2,p2,p2,p3,p5,p283,p777167,True.intro⟩ (by decide +kernel)

theorem p26528535863 : Nat.Prime 26528535863 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,83,157,239,4259])
    ⟨p2,p83,p157,p239,p4259,True.intro⟩ (by decide +kernel)

theorem p26529832247 : Nat.Prime 26529832247 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,51599,257077])
    ⟨p2,p51599,p257077,True.intro⟩ (by decide +kernel)

theorem p26667316649 : Nat.Prime 26667316649 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,7,7,68028869])
    ⟨p2,p2,p2,p7,p7,p68028869,True.intro⟩ (by decide +kernel)

theorem p26667810409 : Nat.Prime 26667810409 :=
  prime_packet (g:=13) (width:=36) (qs:=[2,2,2,3,22877,48571])
    ⟨p2,p2,p2,p3,p22877,p48571,True.intro⟩ (by decide +kernel)

theorem p26807639671 : Nat.Prime 26807639671 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,3,3,5,7,31,41,33479])
    ⟨p2,p3,p3,p5,p7,p31,p41,p33479,True.intro⟩ (by decide +kernel)

theorem p26947164281 : Nat.Prime 26947164281 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,5,673679107])
    ⟨p2,p2,p2,p5,p673679107,True.intro⟩ (by decide +kernel)

theorem p26947880819 : Nat.Prime 26947880819 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,31,61,7125299])
    ⟨p2,p31,p61,p7125299,True.intro⟩ (by decide +kernel)

theorem p26947893593 : Nat.Prime 26947893593 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,97,34726667])
    ⟨p2,p2,p2,p97,p34726667,True.intro⟩ (by decide +kernel)

theorem p26948732507 : Nat.Prime 26948732507 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,23,585842011])
    ⟨p2,p23,p585842011,True.intro⟩ (by decide +kernel)

theorem p27089952479 : Nat.Prime 27089952479 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,13544976239])
    ⟨p2,p13544976239,True.intro⟩ (by decide +kernel)

theorem p27380857157 : Nat.Prime 27380857157 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,1069,6403381])
    ⟨p2,p2,p1069,p6403381,True.intro⟩ (by decide +kernel)

theorem p27381064877 : Nat.Prime 27381064877 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,11,61,10201589])
    ⟨p2,p2,p11,p61,p10201589,True.intro⟩ (by decide +kernel)

theorem p27527759009 : Nat.Prime 27527759009 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,2,2,599,1436131])
    ⟨p2,p2,p2,p2,p2,p599,p1436131,True.intro⟩ (by decide +kernel)

theorem p27675726319 : Nat.Prime 27675726319 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,3,18691,82261])
    ⟨p2,p3,p3,p18691,p82261,True.intro⟩ (by decide +kernel)

theorem p27676332763 : Nat.Prime 27676332763 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,13,773,459023])
    ⟨p2,p3,p13,p773,p459023,True.intro⟩ (by decide +kernel)

theorem p27676341733 : Nat.Prime 27676341733 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,13,37,4794931])
    ⟨p2,p2,p3,p13,p37,p4794931,True.intro⟩ (by decide +kernel)

theorem p27826555277 : Nat.Prime 27826555277 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,13,827,647069])
    ⟨p2,p2,p13,p827,p647069,True.intro⟩ (by decide +kernel)

theorem p27826762961 : Nat.Prime 27826762961 :=
  prime_packet (g:=6) (width:=36) (qs:=[2,2,2,2,5,347834537])
    ⟨p2,p2,p2,p2,p5,p347834537,True.intro⟩ (by decide +kernel)

theorem p27978613363 : Nat.Prime 27978613363 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,3,7,17,19,47,14627])
    ⟨p2,p3,p3,p7,p17,p19,p47,p14627,True.intro⟩ (by decide +kernel)

theorem p27978613843 : Nat.Prime 27978613843 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,127,36717341])
    ⟨p2,p3,p127,p36717341,True.intro⟩ (by decide +kernel)

theorem p28131917717 : Nat.Prime 28131917717 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,7,1004711347])
    ⟨p2,p2,p7,p1004711347,True.intro⟩ (by decide +kernel)

theorem p28132407337 : Nat.Prime 28132407337 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,2,2,3,11,106562149])
    ⟨p2,p2,p2,p3,p11,p106562149,True.intro⟩ (by decide +kernel)

theorem p28132447333 : Nat.Prime 28132447333 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,11,23,41,226007])
    ⟨p2,p2,p3,p11,p23,p41,p226007,True.intro⟩ (by decide +kernel)

theorem p28132548313 : Nat.Prime 28132548313 :=
  prime_packet (g:=15) (width:=36) (qs:=[2,2,2,3,11,2393,44531])
    ⟨p2,p2,p2,p3,p11,p2393,p44531,True.intro⟩ (by decide +kernel)

theorem p28288193459 : Nat.Prime 28288193459 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,7,41,2999,16433])
    ⟨p2,p7,p41,p2999,p16433,True.intro⟩ (by decide +kernel)

theorem p28444449427 : Nat.Prime 28444449427 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,283,16751737])
    ⟨p2,p3,p283,p16751737,True.intro⟩ (by decide +kernel)

theorem p28444496629 : Nat.Prime 28444496629 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,17,443,449,701])
    ⟨p2,p2,p3,p17,p443,p449,p701,True.intro⟩ (by decide +kernel)

theorem p28444497649 : Nat.Prime 28444497649 :=
  prime_packet (g:=11) (width:=36) (qs:=[2,2,2,2,3,7,7,17,711397])
    ⟨p2,p2,p2,p2,p3,p7,p7,p17,p711397,True.intro⟩ (by decide +kernel)

theorem p28445031113 : Nat.Prime 28445031113 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,431,8249719])
    ⟨p2,p2,p2,p431,p8249719,True.intro⟩ (by decide +kernel)

theorem p28445875219 : Nat.Prime 28445875219 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,3,3,31,307,55351])
    ⟨p2,p3,p3,p3,p31,p307,p55351,True.intro⟩ (by decide +kernel)

theorem p28445877529 : Nat.Prime 28445877529 :=
  prime_packet (g:=21) (width:=36) (qs:=[2,2,2,3,83,719,19861])
    ⟨p2,p2,p2,p3,p83,p719,p19861,True.intro⟩ (by decide +kernel)

theorem p28445884459 : Nat.Prime 28445884459 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,2963,1600061])
    ⟨p2,p3,p2963,p1600061,True.intro⟩ (by decide +kernel)

theorem p28764684323 : Nat.Prime 28764684323 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,11,61,197,108803])
    ⟨p2,p11,p61,p197,p108803,True.intro⟩ (by decide +kernel)

theorem p28765181597 : Nat.Prime 28765181597 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,1553,4630583])
    ⟨p2,p2,p1553,p4630583,True.intro⟩ (by decide +kernel)

theorem p28927791187 : Nat.Prime 28927791187 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,7,688756933])
    ⟨p2,p3,p7,p688756933,True.intro⟩ (by decide +kernel)

theorem p28928018087 : Nat.Prime 28928018087 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,11,53,24809621])
    ⟨p2,p11,p53,p24809621,True.intro⟩ (by decide +kernel)

theorem p29257197623 : Nat.Prime 29257197623 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2111,6929701])
    ⟨p2,p2111,p6929701,True.intro⟩ (by decide +kernel)

theorem p29425675397 : Nat.Prime 29425675397 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,13,565878373])
    ⟨p2,p2,p13,p565878373,True.intro⟩ (by decide +kernel)

theorem p29425781519 : Nat.Prime 29425781519 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,7,757,2776541])
    ⟨p2,p7,p757,p2776541,True.intro⟩ (by decide +kernel)

theorem p29768056733 : Nat.Prime 29768056733 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,19,1741,224977])
    ⟨p2,p2,p19,p1741,p224977,True.intro⟩ (by decide +kernel)

theorem p30118363991 : Nat.Prime 30118363991 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,5,11,13,17,281,4409])
    ⟨p2,p5,p11,p13,p17,p281,p4409,True.intro⟩ (by decide +kernel)

theorem p30476817967 : Nat.Prime 30476817967 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,7,17,23,1855853])
    ⟨p2,p3,p7,p17,p23,p1855853,True.intro⟩ (by decide +kernel)

theorem p30476819039 : Nat.Prime 30476819039 :=
  prime_packet (g:=7) (width:=36) (qs:=[2,22811,668029])
    ⟨p2,p22811,p668029,True.intro⟩ (by decide +kernel)

theorem p30476931223 : Nat.Prime 30476931223 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,3,139,36543083])
    ⟨p2,p3,p139,p36543083,True.intro⟩ (by decide +kernel)

theorem p30477503267 : Nat.Prime 30477503267 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,7,2176964519])
    ⟨p2,p7,p2176964519,True.intro⟩ (by decide +kernel)

theorem p30477721051 : Nat.Prime 30477721051 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,3,5,5,7,41,47,5021])
    ⟨p2,p3,p3,p5,p5,p7,p41,p47,p5021,True.intro⟩ (by decide +kernel)

theorem p30477733211 : Nat.Prime 30477733211 :=
  prime_packet (g:=6) (width:=36) (qs:=[2,5,53,57505157])
    ⟨p2,p5,p53,p57505157,True.intro⟩ (by decide +kernel)

theorem p30843890351 : Nat.Prime 30843890351 :=
  prime_packet (g:=14) (width:=36) (qs:=[2,5,5,7,7,13,19,50969])
    ⟨p2,p5,p5,p7,p7,p13,p19,p50969,True.intro⟩ (by decide +kernel)

theorem p30844356611 : Nat.Prime 30844356611 :=
  prime_packet (g:=6) (width:=36) (qs:=[2,5,19,181,659,1361])
    ⟨p2,p5,p19,p181,p659,p1361,True.intro⟩ (by decide +kernel)

theorem p31030784377 : Nat.Prime 31030784377 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2,2,3,37,83,421019])
    ⟨p2,p2,p2,p3,p37,p83,p421019,True.intro⟩ (by decide +kernel)

theorem p31031058689 : Nat.Prime 31031058689 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,2,2,2,2,2,7,7,2473777])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p7,p7,p2473777,True.intro⟩ (by decide +kernel)

theorem p31411101143 : Nat.Prime 31411101143 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,167,94045213])
    ⟨p2,p167,p94045213,True.intro⟩ (by decide +kernel)

theorem p31411690733 : Nat.Prime 31411690733 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,23,113,421,7177])
    ⟨p2,p2,p23,p113,p421,p7177,True.intro⟩ (by decide +kernel)

theorem p31604970647 : Nat.Prime 31604970647 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,29,937,581551])
    ⟨p2,p29,p937,p581551,True.intro⟩ (by decide +kernel)

theorem p31605575531 : Nat.Prime 31605575531 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,5,3160557553])
    ⟨p2,p5,p3160557553,True.intro⟩ (by decide +kernel)

theorem p31605944627 : Nat.Prime 31605944627 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,15802972313])
    ⟨p2,p15802972313,True.intro⟩ (by decide +kernel)

theorem p31606301249 : Nat.Prime 31606301249 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,2,2,2,2,2,493848457])
    ⟨p2,p2,p2,p2,p2,p2,p493848457,True.intro⟩ (by decide +kernel)

theorem p31606344241 : Nat.Prime 31606344241 :=
  prime_packet (g:=19) (width:=36) (qs:=[2,2,2,2,3,5,17,23,37,9103])
    ⟨p2,p2,p2,p2,p3,p5,p17,p23,p37,p9103,True.intro⟩ (by decide +kernel)

theorem p32000538839 : Nat.Prime 32000538839 :=
  prime_packet (g:=11) (width:=36) (qs:=[2,16000269419])
    ⟨p2,p16000269419,True.intro⟩ (by decide +kernel)

theorem p32000539453 : Nat.Prime 32000539453 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,2,3,7,380958803])
    ⟨p2,p2,p3,p7,p380958803,True.intro⟩ (by decide +kernel)

theorem p32001378587 : Nat.Prime 32001378587 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,16000689293])
    ⟨p2,p16000689293,True.intro⟩ (by decide +kernel)

theorem p32406699623 : Nat.Prime 32406699623 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,11,9007,163543])
    ⟨p2,p11,p9007,p163543,True.intro⟩ (by decide +kernel)

theorem p32612014679 : Nat.Prime 32612014679 :=
  prime_packet (g:=17) (width:=36) (qs:=[2,43,379209473])
    ⟨p2,p43,p379209473,True.intro⟩ (by decide +kernel)

theorem p32612259683 : Nat.Prime 32612259683 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,23,708962167])
    ⟨p2,p23,p708962167,True.intro⟩ (by decide +kernel)

theorem p32821189459 : Nat.Prime 32821189459 :=
  prime_packet (g:=2) (width:=36) (qs:=[2,3,5470198243])
    ⟨p2,p3,p5470198243,True.intro⟩ (by decide +kernel)

theorem p32821189657 : Nat.Prime 32821189657 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2,2,3,21803,62723])
    ⟨p2,p2,p2,p3,p21803,p62723,True.intro⟩ (by decide +kernel)

theorem p32821541713 : Nat.Prime 32821541713 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2,2,2,3,3,3,75975791])
    ⟨p2,p2,p2,p2,p3,p3,p3,p75975791,True.intro⟩ (by decide +kernel)

theorem p33032319937 : Nat.Prime 33032319937 :=
  prime_packet (g:=5) (width:=36) (qs:=[2,2,2,2,2,2,3,7,11,2234329])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p11,p2234329,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

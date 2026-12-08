import AllSquareTriples
import TripleFullP000
import TripleFullP030
import TripleFullP004
import TripleFullP006
import TripleFullP127
import TripleFullP001
import TripleFullP068
import TripleFullP064
import TripleFullP101
import TripleFullP035
import TripleFullP137
import TripleFullP082
import TripleFullP003
import TripleFullP115
import TripleFullP078
import TripleFullP134
import TripleFullP105
import TripleFullP102
import TripleFullP007
import TripleFullP070
import TripleFullP126
import TripleFullP002
import TripleFullP057
import TripleFullP128
import TripleFullP121
import TripleFullP076
import TripleFullP044
import TripleFullP066
import TripleFullP018
import TripleFullP019
import TripleFullP138
import TripleFullP077
import TripleFullP130
import TripleFullP074
import TripleFullP109
import TripleFullP136
import TripleFullP046
import TripleFullP079
import TripleFullP100
import TripleFullP142
import TripleFullP088
import TripleFullP116
import TripleFullP034
import TripleFullP086
import TripleFullP029
import TripleFullP073
import TripleFullP122
import TripleFullP065
import TripleFullP013
import TripleFullP067
import TripleFullP103
import TripleFullP104
import TripleFullP005
import TripleFullP012
import TripleFullP054
import TripleFullP060
import TripleFullP015
import TripleFullP084
import TripleFullP108
import TripleFullP113
import TripleFullP008
import TripleFullP069
import TripleFullP089
import TripleFullP063
import TripleFullP125
import TripleFullP141
import TripleFullP081
import TripleFullP094
import TripleFullP120
import TripleFullP059
import TripleFullP087
import TripleFullP053
import TripleFullP110
import TripleFullP117
import TripleFullP039
import TripleFullP028
import TripleFullP045
import TripleFullP010
import TripleFullP014
import TripleFullP123
import TripleFullP093
import TripleFullP026
import TripleFullP056

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240441479991 : Nat.Prime 10240441479991 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,3,3,5,19,43777,45599])
    ⟨p2,p3,p3,p3,p5,p19,p43777,p45599,True.intro⟩ (by decide +kernel)

theorem p10240441480111 : Nat.Prime 10240441480111 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,5,137,211,2671,4421])
    ⟨p2,p3,p5,p137,p211,p2671,p4421,True.intro⟩ (by decide +kernel)

theorem p10240441480349 : Nat.Prime 10240441480349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,107,23926265141])
    ⟨p2,p2,p107,p23926265141,True.intro⟩ (by decide +kernel)

theorem p10240441480499 : Nat.Prime 10240441480499 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,41,157,887,896771])
    ⟨p2,p41,p157,p887,p896771,True.intro⟩ (by decide +kernel)

theorem p10240441480601 : Nat.Prime 10240441480601 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,257,317,628487])
    ⟨p2,p2,p2,p5,p5,p257,p317,p628487,True.intro⟩ (by decide +kernel)

theorem p10240441481161 : Nat.Prime 10240441481161 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,3,5,11,37,69891083])
    ⟨p2,p2,p2,p3,p3,p5,p11,p37,p69891083,True.intro⟩ (by decide +kernel)

theorem p10240441482221 : Nat.Prime 10240441482221 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,41,211,881,67181])
    ⟨p2,p2,p5,p41,p211,p881,p67181,True.intro⟩ (by decide +kernel)

theorem p10240441482449 : Nat.Prime 10240441482449 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640027592653])
    ⟨p2,p2,p2,p2,p640027592653,True.intro⟩ (by decide +kernel)

theorem p10240441482763 : Nat.Prime 10240441482763 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,269,449,4710289])
    ⟨p2,p3,p3,p269,p449,p4710289,True.intro⟩ (by decide +kernel)

theorem p10240441483109 : Nat.Prime 10240441483109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2539,1008314443])
    ⟨p2,p2,p2539,p1008314443,True.intro⟩ (by decide +kernel)

theorem p10240441483361 : Nat.Prime 10240441483361 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,5,11,29,73,2748433])
    ⟨p2,p2,p2,p2,p2,p5,p11,p29,p73,p2748433,True.intro⟩ (by decide +kernel)

theorem p10240441483729 : Nat.Prime 10240441483729 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,213342530911])
    ⟨p2,p2,p2,p2,p3,p213342530911,True.intro⟩ (by decide +kernel)

theorem p10240441483801 : Nat.Prime 10240441483801 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,3,5,5,11,11,141052913])
    ⟨p2,p2,p2,p3,p5,p5,p11,p11,p141052913,True.intro⟩ (by decide +kernel)

theorem p10240441483873 : Nat.Prime 10240441483873 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,17,79,79427599])
    ⟨p2,p2,p2,p2,p2,p3,p17,p79,p79427599,True.intro⟩ (by decide +kernel)

theorem p10240441484347 : Nat.Prime 10240441484347 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,29,79,101,2458667])
    ⟨p2,p3,p3,p29,p79,p101,p2458667,True.intro⟩ (by decide +kernel)

theorem p10240441485397 : Nat.Prime 10240441485397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,149,5179,1105873])
    ⟨p2,p2,p3,p149,p5179,p1105873,True.intro⟩ (by decide +kernel)

theorem p10240441486423 : Nat.Prime 10240441486423 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,17,14342355023])
    ⟨p2,p3,p7,p17,p14342355023,True.intro⟩ (by decide +kernel)

theorem p10240441487981 : Nat.Prime 10240441487981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,11,79,1741,338431])
    ⟨p2,p2,p5,p11,p79,p1741,p338431,True.intro⟩ (by decide +kernel)

theorem p10240441488031 : Nat.Prime 10240441488031 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,13,26257542277])
    ⟨p2,p3,p5,p13,p26257542277,True.intro⟩ (by decide +kernel)

theorem p10240441488973 : Nat.Prime 10240441488973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,17,149,167,211,3187])
    ⟨p2,p2,p3,p3,p17,p149,p167,p211,p3187,True.intro⟩ (by decide +kernel)

theorem p10240441490861 : Nat.Prime 10240441490861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,157,179,2602783])
    ⟨p2,p2,p5,p7,p157,p179,p2602783,True.intro⟩ (by decide +kernel)

theorem p10240441491353 : Nat.Prime 10240441491353 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,19,3963019153])
    ⟨p2,p2,p2,p17,p19,p3963019153,True.intro⟩ (by decide +kernel)

theorem p10240441494313 : Nat.Prime 10240441494313 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,229,937,1988531])
    ⟨p2,p2,p2,p3,p229,p937,p1988531,True.intro⟩ (by decide +kernel)

theorem p10240441495301 : Nat.Prime 10240441495301 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,5,5,128563,796531])
    ⟨p2,p2,p5,p5,p128563,p796531,True.intro⟩ (by decide +kernel)

theorem p10240441499209 : Nat.Prime 10240441499209 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,1259,17623,19231])
    ⟨p2,p2,p2,p3,p1259,p17623,p19231,True.intro⟩ (by decide +kernel)

theorem p10240441500469 : Nat.Prime 10240441500469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853370125039])
    ⟨p2,p2,p3,p853370125039,True.intro⟩ (by decide +kernel)

theorem p10240441501247 : Nat.Prime 10240441501247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,17,53,227,2275859])
    ⟨p2,p11,p17,p53,p227,p2275859,True.intro⟩ (by decide +kernel)

theorem p10240441504477 : Nat.Prime 10240441504477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,17,50198242669])
    ⟨p2,p2,p3,p17,p50198242669,True.intro⟩ (by decide +kernel)

theorem p10240441505027 : Nat.Prime 10240441505027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,691,4339,1707737])
    ⟨p2,p691,p4339,p1707737,True.intro⟩ (by decide +kernel)

theorem p10240441506857 : Nat.Prime 10240441506857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,11,17,19,360274469])
    ⟨p2,p2,p2,p11,p17,p19,p360274469,True.intro⟩ (by decide +kernel)

theorem p10240441509167 : Nat.Prime 10240441509167 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,465474614053])
    ⟨p2,p11,p465474614053,True.intro⟩ (by decide +kernel)

theorem p10240441509203 : Nat.Prime 10240441509203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,73,4125882961])
    ⟨p2,p17,p73,p4125882961,True.intro⟩ (by decide +kernel)

theorem p10240441509433 : Nat.Prime 10240441509433 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,1109,2663,144479])
    ⟨p2,p2,p2,p3,p1109,p2663,p144479,True.intro⟩ (by decide +kernel)

theorem p10240441510933 : Nat.Prime 10240441510933 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,3,293,323614003])
    ⟨p2,p2,p3,p3,p3,p293,p323614003,True.intro⟩ (by decide +kernel)

theorem p10240441511609 : Nat.Prime 10240441511609 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,11,5557,2991559])
    ⟨p2,p2,p2,p7,p11,p5557,p2991559,True.intro⟩ (by decide +kernel)

theorem p10240441511857 : Nat.Prime 10240441511857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,23,151,61428889])
    ⟨p2,p2,p2,p2,p3,p23,p151,p61428889,True.intro⟩ (by decide +kernel)

theorem p10240441512023 : Nat.Prime 10240441512023 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120220756011])
    ⟨p2,p5120220756011,True.intro⟩ (by decide +kernel)

theorem p10240441512193 : Nat.Prime 10240441512193 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,2,2,2,3,3,461,9641293])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p461,p9641293,True.intro⟩ (by decide +kernel)

theorem p10240441513177 : Nat.Prime 10240441513177 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,43,1417558349])
    ⟨p2,p2,p2,p3,p7,p43,p1417558349,True.intro⟩ (by decide +kernel)

theorem p10240441513727 : Nat.Prime 10240441513727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,1129,4535182247])
    ⟨p2,p1129,p4535182247,True.intro⟩ (by decide +kernel)

theorem p10240441515049 : Nat.Prime 10240441515049 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,58043,7351189])
    ⟨p2,p2,p2,p3,p58043,p7351189,True.intro⟩ (by decide +kernel)

theorem p10240441515947 : Nat.Prime 10240441515947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,79,41669,1555423])
    ⟨p2,p79,p41669,p1555423,True.intro⟩ (by decide +kernel)

theorem p10240441515989 : Nat.Prime 10240441515989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,449,5701804853])
    ⟨p2,p2,p449,p5701804853,True.intro⟩ (by decide +kernel)

theorem p10240441516313 : Nat.Prime 10240441516313 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,181,1010304017])
    ⟨p2,p2,p2,p7,p181,p1010304017,True.intro⟩ (by decide +kernel)

theorem p10240441516549 : Nat.Prime 10240441516549 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,3,3,3,3,23,659,695087])
    ⟨p2,p2,p3,p3,p3,p3,p3,p23,p659,p695087,True.intro⟩ (by decide +kernel)

theorem p10240441516777 : Nat.Prime 10240441516777 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426685063199])
    ⟨p2,p2,p2,p3,p426685063199,True.intro⟩ (by decide +kernel)

theorem p10240441516919 : Nat.Prime 10240441516919 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,173,10739,2755997])
    ⟨p2,p173,p10739,p2755997,True.intro⟩ (by decide +kernel)

theorem p10240441517063 : Nat.Prime 10240441517063 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,283,122963,147139])
    ⟨p2,p283,p122963,p147139,True.intro⟩ (by decide +kernel)

theorem p10240441517297 : Nat.Prime 10240441517297 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,789749,810419])
    ⟨p2,p2,p2,p2,p789749,p810419,True.intro⟩ (by decide +kernel)

theorem p10240441521097 : Nat.Prime 10240441521097 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,359,1188537781])
    ⟨p2,p2,p2,p3,p359,p1188537781,True.intro⟩ (by decide +kernel)

theorem p10240441525073 : Nat.Prime 10240441525073 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11,47,1433,863897])
    ⟨p2,p2,p2,p2,p11,p47,p1433,p863897,True.intro⟩ (by decide +kernel)

theorem p10240441528309 : Nat.Prime 10240441528309 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,61,149,93890431])
    ⟨p2,p2,p3,p61,p149,p93890431,True.intro⟩ (by decide +kernel)

theorem p10240441529909 : Nat.Prime 10240441529909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,97,757,2050889])
    ⟨p2,p2,p17,p97,p757,p2050889,True.intro⟩ (by decide +kernel)

theorem p10240441529917 : Nat.Prime 10240441529917 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,13,563,116596547])
    ⟨p2,p2,p3,p13,p563,p116596547,True.intro⟩ (by decide +kernel)

theorem p10240441530113 : Nat.Prime 10240441530113 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,17,19,31,997,4007])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p17,p19,p31,p997,p4007,True.intro⟩ (by decide +kernel)

theorem p10240441530173 : Nat.Prime 10240441530173 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365730054649])
    ⟨p2,p2,p7,p365730054649,True.intro⟩ (by decide +kernel)

theorem p10240441530901 : Nat.Prime 10240441530901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,7,23,47,463,9743])
    ⟨p2,p2,p3,p5,p5,p7,p23,p47,p463,p9743,True.intro⟩ (by decide +kernel)

theorem p10240441531121 : Nat.Prime 10240441531121 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,271853,470863])
    ⟨p2,p2,p2,p2,p5,p271853,p470863,True.intro⟩ (by decide +kernel)

theorem p10240441531189 : Nat.Prime 10240441531189 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,13229,5864321])
    ⟨p2,p2,p3,p11,p13229,p5864321,True.intro⟩ (by decide +kernel)

theorem p10240441531357 : Nat.Prime 10240441531357 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3347,254965679])
    ⟨p2,p2,p3,p3347,p254965679,True.intro⟩ (by decide +kernel)

theorem p10240441532681 : Nat.Prime 10240441532681 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,401,638431517])
    ⟨p2,p2,p2,p5,p401,p638431517,True.intro⟩ (by decide +kernel)

theorem p10240441534399 : Nat.Prime 10240441534399 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,271,6359,990397])
    ⟨p2,p3,p271,p6359,p990397,True.intro⟩ (by decide +kernel)

theorem p10240441535281 : Nat.Prime 10240441535281 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,5,11,17,19,12009149])
    ⟨p2,p2,p2,p2,p3,p5,p11,p17,p19,p12009149,True.intro⟩ (by decide +kernel)

theorem p10240441535791 : Nat.Prime 10240441535791 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,17,10993,608851])
    ⟨p2,p3,p3,p5,p17,p10993,p608851,True.intro⟩ (by decide +kernel)

theorem p10240441536229 : Nat.Prime 10240441536229 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,853370128019])
    ⟨p2,p2,p3,p853370128019,True.intro⟩ (by decide +kernel)

theorem p10240441536341 : Nat.Prime 10240441536341 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,41,12488343337])
    ⟨p2,p2,p5,p41,p12488343337,True.intro⟩ (by decide +kernel)

theorem p10240441536671 : Nat.Prime 10240441536671 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,1024044153667])
    ⟨p2,p5,p1024044153667,True.intro⟩ (by decide +kernel)

theorem p10240441537517 : Nat.Prime 10240441537517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560110384379])
    ⟨p2,p2,p2560110384379,True.intro⟩ (by decide +kernel)

theorem p10240441537649 : Nat.Prime 10240441537649 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,7,29,277,11382113])
    ⟨p2,p2,p2,p2,p7,p29,p277,p11382113,True.intro⟩ (by decide +kernel)

theorem p10240441537679 : Nat.Prime 10240441537679 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,11,173,3613,744701])
    ⟨p2,p11,p173,p3613,p744701,True.intro⟩ (by decide +kernel)

theorem p10240441537889 : Nat.Prime 10240441537889 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,281,293,3886823])
    ⟨p2,p2,p2,p2,p2,p281,p293,p3886823,True.intro⟩ (by decide +kernel)

theorem p10240441538009 : Nat.Prime 10240441538009 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,11,461,22947871])
    ⟨p2,p2,p2,p11,p11,p461,p22947871,True.intro⟩ (by decide +kernel)

theorem p10240441539253 : Nat.Prime 10240441539253 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,269,3172379659])
    ⟨p2,p2,p3,p269,p3172379659,True.intro⟩ (by decide +kernel)

theorem p10240441539527 : Nat.Prime 10240441539527 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,373,4513,276517])
    ⟨p2,p11,p373,p4513,p276517,True.intro⟩ (by decide +kernel)

theorem p10240441541119 : Nat.Prime 10240441541119 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,61,3313,938369])
    ⟨p2,p3,p3,p3,p61,p3313,p938369,True.intro⟩ (by decide +kernel)

theorem p10240441543771 : Nat.Prime 10240441543771 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,43067,7925977])
    ⟨p2,p3,p5,p43067,p7925977,True.intro⟩ (by decide +kernel)

theorem p10240441546787 : Nat.Prime 10240441546787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,47,97,211,673,719])
    ⟨p2,p11,p47,p97,p211,p673,p719,True.intro⟩ (by decide +kernel)

theorem p10240441547863 : Nat.Prime 10240441547863 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,79,1439,3041,4937])
    ⟨p2,p3,p79,p1439,p3041,p4937,True.intro⟩ (by decide +kernel)

theorem p10240441548329 : Nat.Prime 10240441548329 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,829,919,1680191])
    ⟨p2,p2,p2,p829,p919,p1680191,True.intro⟩ (by decide +kernel)

theorem p10240441549099 : Nat.Prime 10240441549099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,359,11777,403681])
    ⟨p2,p3,p359,p11777,p403681,True.intro⟩ (by decide +kernel)

theorem p10240441549489 : Nat.Prime 10240441549489 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,3,3,2617,9057977])
    ⟨p2,p2,p2,p2,p3,p3,p3,p2617,p9057977,True.intro⟩ (by decide +kernel)

theorem p10240441550039 : Nat.Prime 10240441550039 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,7,249181,419351])
    ⟨p2,p7,p7,p249181,p419351,True.intro⟩ (by decide +kernel)

theorem p10240441550413 : Nat.Prime 10240441550413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,2239,381138959])
    ⟨p2,p2,p3,p2239,p381138959,True.intro⟩ (by decide +kernel)

theorem p10240441550539 : Nat.Prime 10240441550539 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,941,1813751603])
    ⟨p2,p3,p941,p1813751603,True.intro⟩ (by decide +kernel)

theorem p10240441550701 : Nat.Prime 10240441550701 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,5,397,85981877])
    ⟨p2,p2,p3,p5,p5,p397,p85981877,True.intro⟩ (by decide +kernel)

theorem p10240441550711 : Nat.Prime 10240441550711 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,5,7,1321,1321,83833])
    ⟨p2,p5,p7,p1321,p1321,p83833,True.intro⟩ (by decide +kernel)

theorem p10240441550849 : Nat.Prime 10240441550849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,2,37217,134353])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p37217,p134353,True.intro⟩ (by decide +kernel)

theorem p10240441550897 : Nat.Prime 10240441550897 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,6481,7867,12553])
    ⟨p2,p2,p2,p2,p6481,p7867,p12553,True.intro⟩ (by decide +kernel)

theorem p10240441550909 : Nat.Prime 10240441550909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,353,7252437359])
    ⟨p2,p2,p353,p7252437359,True.intro⟩ (by decide +kernel)

theorem p10240441550923 : Nat.Prime 10240441550923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,47,467,1279,5527])
    ⟨p2,p3,p11,p47,p467,p1279,p5527,True.intro⟩ (by decide +kernel)

theorem p10240441550947 : Nat.Prime 10240441550947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,275503,688333])
    ⟨p2,p3,p3,p3,p275503,p688333,True.intro⟩ (by decide +kernel)

theorem p10240441551091 : Nat.Prime 10240441551091 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,5,17,17,37,10640857])
    ⟨p2,p3,p3,p5,p17,p17,p37,p10640857,True.intro⟩ (by decide +kernel)

theorem p10240441551371 : Nat.Prime 10240441551371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,23,2153,20679823])
    ⟨p2,p5,p23,p2153,p20679823,True.intro⟩ (by decide +kernel)

theorem p10240441551467 : Nat.Prime 10240441551467 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,731460110819])
    ⟨p2,p7,p731460110819,True.intro⟩ (by decide +kernel)

theorem p10240441551709 : Nat.Prime 10240441551709 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,83,33083,310781])
    ⟨p2,p2,p3,p83,p33083,p310781,True.intro⟩ (by decide +kernel)

theorem p10240441551827 : Nat.Prime 10240441551827 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,859,5960676107])
    ⟨p2,p859,p5960676107,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

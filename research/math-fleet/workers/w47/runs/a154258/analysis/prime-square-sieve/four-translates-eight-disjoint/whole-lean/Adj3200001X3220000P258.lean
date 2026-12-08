import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P040
import Adj3200001X3220000P161
import Adj3200001X3220000P001
import Adj3200001X3220000P131
import Adj3200001X3220000P061
import Adj3200001X3220000P170
import Adj3200001X3220000P187
import Adj3200001X3220000P169
import Adj3200001X3220000P180
import Adj3200001X3220000P166
import Adj3200001X3220000P152
import Adj3200001X3220000P003
import Adj3200001X3220000P162
import Adj3200001X3220000P047
import Adj3200001X3220000P098
import Adj3200001X3220000P074
import Adj3200001X3220000P036
import Adj3200001X3220000P049
import Adj3200001X3220000P005
import Adj3200001X3220000P091
import Adj3200001X3220000P014
import Adj3200001X3220000P155
import Adj3200001X3220000P065
import Adj3200001X3220000P119
import Adj3200001X3220000P008
import Adj3200001X3220000P011
import Adj3200001X3220000P072
import Adj3200001X3220000P189
import Adj3200001X3220000P026
import Adj3200001X3220000P029
import Adj3200001X3220000P125
import Adj3200001X3220000P202
import Adj3200001X3220000P106
import Adj3200001X3220000P079
import Adj3200001X3220000P183
import Adj3200001X3220000P097
import Adj3200001X3220000P090
import Adj3200001X3220000P082
import Adj3200001X3220000P006
import Adj3200001X3220000P108
import Adj3200001X3220000P085
import Adj3200001X3220000P195
import Adj3200001X3220000P016
import Adj3200001X3220000P109
import Adj3200001X3220000P004
import Adj3200001X3220000P194
import Adj3200001X3220000P052
import Adj3200001X3220000P130
import Adj3200001X3220000P045
import Adj3200001X3220000P054
import Adj3200001X3220000P007
import Adj3200001X3220000P015
import Adj3200001X3220000P021
import Adj3200001X3220000P167
import Adj3200001X3220000P002
import Adj3200001X3220000P023
import Adj3200001X3220000P164
import Adj3200001X3220000P171
import Adj3200001X3220000P133
import Adj3200001X3220000P191
import Adj3200001X3220000P089
import Adj3200001X3220000P144
import Adj3200001X3220000P083
import Adj3200001X3220000P101
import Adj3200001X3220000P010
import Adj3200001X3220000P100
import Adj3200001X3220000P153
import Adj3200001X3220000P160
import Adj3200001X3220000P103
import Adj3200001X3220000P028
import Adj3200001X3220000P087
import Adj3200001X3220000P031
import Adj3200001X3220000P058
import Adj3200001X3220000P190
import Adj3200001X3220000P024
import Adj3200001X3220000P063
import Adj3200001X3220000P188
import Adj3200001X3220000P041
import Adj3200001X3220000P123
import Adj3200001X3220000P146
import Adj3200001X3220000P148
import Adj3200001X3220000P168
import Adj3200001X3220000P034
import Adj3200001X3220000P046
import Adj3200001X3220000P137
import Adj3200001X3220000P018
import Adj3200001X3220000P116
import Adj3200001X3220000P192
import Adj3200001X3220000P165
import Adj3200001X3220000P044
import Adj3200001X3220000P113
import Adj3200001X3220000P185
import Adj3200001X3220000P055

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p10299741280993 : Nat.Prime 10299741280993 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,3,17,19,23,29,55333])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p17,p19,p23,p29,p55333,True.intro⟩ (by decide +kernel)

theorem p10299741281029 : Nat.Prime 10299741281029 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,283,1010967931])
    ⟨p2,p2,p3,p3,p283,p1010967931,True.intro⟩ (by decide +kernel)

theorem p10299792611401 : Nat.Prime 10299792611401 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,5,821,20909039])
    ⟨p2,p2,p2,p3,p5,p5,p821,p20909039,True.intro⟩ (by decide +kernel)

theorem p10299792619297 : Nat.Prime 10299792619297 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,19,31,379,160207])
    ⟨p2,p2,p2,p2,p2,p3,p3,p19,p31,p379,p160207,True.intro⟩ (by decide +kernel)

theorem p10299792629569 : Nat.Prime 10299792629569 :=
  prime_packet (g:=29) (width:=45) (qs:=[2,2,2,2,2,2,3,13,4126519483])
    ⟨p2,p2,p2,p2,p2,p2,p3,p13,p4126519483,True.intro⟩ (by decide +kernel)

theorem p10299792629641 : Nat.Prime 10299792629641 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,3,5,85831605247])
    ⟨p2,p2,p2,p3,p5,p85831605247,True.intro⟩ (by decide +kernel)

theorem p10299792630073 : Nat.Prime 10299792630073 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,11,41,71,97,233,593])
    ⟨p2,p2,p2,p3,p11,p41,p71,p97,p233,p593,True.intro⟩ (by decide +kernel)

theorem p10299792630133 : Nat.Prime 10299792630133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,29,3288567251])
    ⟨p2,p2,p3,p3,p3,p29,p3288567251,True.intro⟩ (by decide +kernel)

theorem p10299792630151 : Nat.Prime 10299792630151 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,5,5,22888428067])
    ⟨p2,p3,p3,p5,p5,p22888428067,True.intro⟩ (by decide +kernel)

theorem p10299792630227 : Nat.Prime 10299792630227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,229,2044420927])
    ⟨p2,p11,p229,p2044420927,True.intro⟩ (by decide +kernel)

theorem p10299818284177 : Nat.Prime 10299818284177 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,769,279037123])
    ⟨p2,p2,p2,p2,p3,p769,p279037123,True.intro⟩ (by decide +kernel)

theorem p10299818296949 : Nat.Prime 10299818296949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2053,1254239929])
    ⟨p2,p2,p2053,p1254239929,True.intro⟩ (by decide +kernel)

theorem p10299818299307 : Nat.Prime 10299818299307 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,47,78737,1391627])
    ⟨p2,p47,p78737,p1391627,True.intro⟩ (by decide +kernel)

theorem p10299818302757 : Nat.Prime 10299818302757 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,547,877,315743])
    ⟨p2,p2,p17,p547,p877,p315743,True.intro⟩ (by decide +kernel)

theorem p10299818303293 : Nat.Prime 10299818303293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,31,44491,88903])
    ⟨p2,p2,p3,p7,p31,p44491,p88903,True.intro⟩ (by decide +kernel)

theorem p10299818304697 : Nat.Prime 10299818304697 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,139,3739,825749])
    ⟨p2,p2,p2,p3,p139,p3739,p825749,True.intro⟩ (by decide +kernel)

theorem p10299818304833 : Nat.Prime 10299818304833 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,7,7,3284380837])
    ⟨p2,p2,p2,p2,p2,p2,p7,p7,p3284380837,True.intro⟩ (by decide +kernel)

theorem p10299818304859 : Nat.Prime 10299818304859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,101,12107,1403849])
    ⟨p2,p3,p101,p12107,p1403849,True.intro⟩ (by decide +kernel)

theorem p10299869633551 : Nat.Prime 10299869633551 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,5,7,23,426495637])
    ⟨p2,p3,p5,p5,p7,p23,p426495637,True.intro⟩ (by decide +kernel)

theorem p10299869647517 : Nat.Prime 10299869647517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,79,89,21542977])
    ⟨p2,p2,p17,p79,p89,p21542977,True.intro⟩ (by decide +kernel)

theorem p10299869650649 : Nat.Prime 10299869650649 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,195401,6588931])
    ⟨p2,p2,p2,p195401,p6588931,True.intro⟩ (by decide +kernel)

theorem p10299869652707 : Nat.Prime 10299869652707 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,113,197,1933,6299])
    ⟨p2,p19,p113,p197,p1933,p6299,True.intro⟩ (by decide +kernel)

theorem p10299869653133 : Nat.Prime 10299869653133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1091,8731,270323])
    ⟨p2,p2,p1091,p8731,p270323,True.intro⟩ (by decide +kernel)

theorem p10299869653841 : Nat.Prime 10299869653841 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,13,17,53,137,80233])
    ⟨p2,p2,p2,p2,p5,p13,p17,p53,p137,p80233,True.intro⟩ (by decide +kernel)

theorem p10299869653867 : Nat.Prime 10299869653867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,13,132049610947])
    ⟨p2,p3,p13,p132049610947,True.intro⟩ (by decide +kernel)

theorem p10299869654257 : Nat.Prime 10299869654257 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,3,7,13,25471,30859])
    ⟨p2,p2,p2,p2,p3,p3,p7,p13,p25471,p30859,True.intro⟩ (by decide +kernel)

theorem p10300010837111 : Nat.Prime 10300010837111 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,86381,11923931])
    ⟨p2,p5,p86381,p11923931,True.intro⟩ (by decide +kernel)

theorem p10300010845043 : Nat.Prime 10300010845043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5150005422521])
    ⟨p2,p5150005422521,True.intro⟩ (by decide +kernel)

theorem p10300010857867 : Nat.Prime 10300010857867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,275459,2077343])
    ⟨p2,p3,p3,p275459,p2077343,True.intro⟩ (by decide +kernel)

theorem p10300010861149 : Nat.Prime 10300010861149 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,61,131,263,408413])
    ⟨p2,p2,p3,p61,p131,p263,p408413,True.intro⟩ (by decide +kernel)

theorem p10300010863211 : Nat.Prime 10300010863211 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,23,44782655927])
    ⟨p2,p5,p23,p44782655927,True.intro⟩ (by decide +kernel)

theorem p10300010864239 : Nat.Prime 10300010864239 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,17,29,929,1249403])
    ⟨p2,p3,p3,p17,p29,p929,p1249403,True.intro⟩ (by decide +kernel)

theorem p10300010865337 : Nat.Prime 10300010865337 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,241,739,803237])
    ⟨p2,p2,p2,p3,p3,p241,p739,p803237,True.intro⟩ (by decide +kernel)

theorem p10300010865691 : Nat.Prime 10300010865691 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,13,541,6973933])
    ⟨p2,p3,p5,p7,p13,p541,p6973933,True.intro⟩ (by decide +kernel)

theorem p10300164854717 : Nat.Prime 10300164854717 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,79,3779,784129])
    ⟨p2,p2,p11,p79,p3779,p784129,True.intro⟩ (by decide +kernel)

theorem p10300164901801 : Nat.Prime 10300164901801 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,5,5,19,23,79,497261])
    ⟨p2,p2,p2,p3,p5,p5,p19,p23,p79,p497261,True.intro⟩ (by decide +kernel)

theorem p10300164914789 : Nat.Prime 10300164914789 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,7,31,4817,2463473])
    ⟨p2,p2,p7,p31,p4817,p2463473,True.intro⟩ (by decide +kernel)

theorem p10300164915353 : Nat.Prime 10300164915353 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,367,467,577867])
    ⟨p2,p2,p2,p13,p367,p467,p577867,True.intro⟩ (by decide +kernel)

theorem p10300164915619 : Nat.Prime 10300164915619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,572231384201])
    ⟨p2,p3,p3,p572231384201,True.intro⟩ (by decide +kernel)

theorem p10300164915643 : Nat.Prime 10300164915643 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7,13331,2628053])
    ⟨p2,p3,p7,p7,p13331,p2628053,True.intro⟩ (by decide +kernel)

theorem p10300164915721 : Nat.Prime 10300164915721 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,5,37,157,3407,4337])
    ⟨p2,p2,p2,p3,p5,p37,p157,p3407,p4337,True.intro⟩ (by decide +kernel)

theorem p10300164915767 : Nat.Prime 10300164915767 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,468189314353])
    ⟨p2,p11,p468189314353,True.intro⟩ (by decide +kernel)

theorem p10300293092233 : Nat.Prime 10300293092233 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,11,11,13,919,98963])
    ⟨p2,p2,p2,p3,p3,p11,p11,p13,p919,p98963,True.intro⟩ (by decide +kernel)

theorem p10300293288907 : Nat.Prime 10300293288907 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,87337,19656223])
    ⟨p2,p3,p87337,p19656223,True.intro⟩ (by decide +kernel)

theorem p10300293290663 : Nat.Prime 10300293290663 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,43,433,276607049])
    ⟨p2,p43,p433,p276607049,True.intro⟩ (by decide +kernel)

theorem p10300293290977 : Nat.Prime 10300293290977 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,13,72889,113233])
    ⟨p2,p2,p2,p2,p2,p3,p13,p72889,p113233,True.intro⟩ (by decide +kernel)

theorem p10300293291017 : Nat.Prime 10300293291017 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5101,13121,19237])
    ⟨p2,p2,p2,p5101,p13121,p19237,True.intro⟩ (by decide +kernel)

theorem p10300293291347 : Nat.Prime 10300293291347 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2053,2508595541])
    ⟨p2,p2053,p2508595541,True.intro⟩ (by decide +kernel)

theorem p10300293291559 : Nat.Prime 10300293291559 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,151,419,1213,22369])
    ⟨p2,p3,p151,p419,p1213,p22369,True.intro⟩ (by decide +kernel)

theorem p10300293291611 : Nat.Prime 10300293291611 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,89,1653337607])
    ⟨p2,p5,p7,p89,p1653337607,True.intro⟩ (by decide +kernel)

theorem p10300370309587 : Nat.Prime 10300370309587 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,17,4808762983])
    ⟨p2,p3,p3,p7,p17,p4808762983,True.intro⟩ (by decide +kernel)

theorem p10300370314517 : Nat.Prime 10300370314517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,5563,27229199])
    ⟨p2,p2,p17,p5563,p27229199,True.intro⟩ (by decide +kernel)

theorem p10300370315003 : Nat.Prime 10300370315003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5150185157501])
    ⟨p2,p5150185157501,True.intro⟩ (by decide +kernel)

theorem p10300370316413 : Nat.Prime 10300370316413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,234099325373])
    ⟨p2,p2,p11,p234099325373,True.intro⟩ (by decide +kernel)

theorem p10300370316793 : Nat.Prime 10300370316793 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,41,14153,739621])
    ⟨p2,p2,p2,p3,p41,p14153,p739621,True.intro⟩ (by decide +kernel)

theorem p10300370317183 : Nat.Prime 10300370317183 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,11,503,103423603])
    ⟨p2,p3,p3,p11,p503,p103423603,True.intro⟩ (by decide +kernel)

theorem p10300370317511 : Nat.Prime 10300370317511 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,7,13,13,1723,505339])
    ⟨p2,p5,p7,p13,p13,p1723,p505339,True.intro⟩ (by decide +kernel)

theorem p10300370317553 : Nat.Prime 10300370317553 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,223,257,1604711])
    ⟨p2,p2,p2,p2,p7,p223,p257,p1604711,True.intro⟩ (by decide +kernel)

theorem p10300447316287 : Nat.Prime 10300447316287 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,47,7621,1597621])
    ⟨p2,p3,p3,p47,p7621,p1597621,True.intro⟩ (by decide +kernel)

theorem p10300447339579 : Nat.Prime 10300447339579 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,11,17,340016087])
    ⟨p2,p3,p3,p3,p3,p11,p17,p340016087,True.intro⟩ (by decide +kernel)

theorem p10300447340713 : Nat.Prime 10300447340713 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3,3,3,12911,410393])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p12911,p410393,True.intro⟩ (by decide +kernel)

theorem p10300447342607 : Nat.Prime 10300447342607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,47,113,969727673])
    ⟨p2,p47,p113,p969727673,True.intro⟩ (by decide +kernel)

theorem p10300447343339 : Nat.Prime 10300447343339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5150223671669])
    ⟨p2,p5150223671669,True.intro⟩ (by decide +kernel)

theorem p10300447343653 : Nat.Prime 10300447343653 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,475427,1805473])
    ⟨p2,p2,p3,p475427,p1805473,True.intro⟩ (by decide +kernel)

theorem p10300447343737 : Nat.Prime 10300447343737 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,3,11,113,1291,29717])
    ⟨p2,p2,p2,p3,p3,p3,p11,p113,p1291,p29717,True.intro⟩ (by decide +kernel)

theorem p10300447343741 : Nat.Prime 10300447343741 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,883,929,627841])
    ⟨p2,p2,p5,p883,p929,p627841,True.intro⟩ (by decide +kernel)

theorem p10300511390353 : Nat.Prime 10300511390353 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,47,34147,133711])
    ⟨p2,p2,p2,p2,p3,p47,p34147,p133711,True.intro⟩ (by decide +kernel)

theorem p10300511511769 : Nat.Prime 10300511511769 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,429187979657])
    ⟨p2,p2,p2,p3,p429187979657,True.intro⟩ (by decide +kernel)

theorem p10300511527861 : Nat.Prime 10300511527861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,171675192131])
    ⟨p2,p2,p3,p5,p171675192131,True.intro⟩ (by decide +kernel)

theorem p10300511529923 : Nat.Prime 10300511529923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,71,2341,4787,6473])
    ⟨p2,p71,p2341,p4787,p6473,True.intro⟩ (by decide +kernel)

theorem p10300511531273 : Nat.Prime 10300511531273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,59,7951,161453])
    ⟨p2,p2,p2,p17,p59,p7951,p161453,True.intro⟩ (by decide +kernel)

theorem p10300511531953 : Nat.Prime 10300511531953 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,17,23599,178301])
    ⟨p2,p2,p2,p2,p3,p3,p17,p23599,p178301,True.intro⟩ (by decide +kernel)

theorem p10300511532323 : Nat.Prime 10300511532323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,11,1613,26388157])
    ⟨p2,p11,p11,p1613,p26388157,True.intro⟩ (by decide +kernel)

theorem p10300511532427 : Nat.Prime 10300511532427 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,89,1657,1777,6551])
    ⟨p2,p3,p89,p1657,p1777,p6551,True.intro⟩ (by decide +kernel)

theorem p10300562862787 : Nat.Prime 10300562862787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,198901,411011])
    ⟨p2,p3,p3,p7,p198901,p411011,True.intro⟩ (by decide +kernel)

theorem p10300562864737 : Nat.Prime 10300562864737 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,107297529841])
    ⟨p2,p2,p2,p2,p2,p3,p107297529841,True.intro⟩ (by decide +kernel)

theorem p10300562880577 : Nat.Prime 10300562880577 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,157,3407,100297])
    ⟨p2,p2,p2,p2,p2,p2,p3,p157,p3407,p100297,True.intro⟩ (by decide +kernel)

theorem p10300562880859 : Nat.Prime 10300562880859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,58193,9833717])
    ⟨p2,p3,p3,p58193,p9833717,True.intro⟩ (by decide +kernel)

theorem p10300562881043 : Nat.Prime 10300562881043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,5309,138586267])
    ⟨p2,p7,p5309,p138586267,True.intro⟩ (by decide +kernel)

theorem p10300562882969 : Nat.Prime 10300562882969 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,41,3533,522871])
    ⟨p2,p2,p2,p17,p41,p3533,p522871,True.intro⟩ (by decide +kernel)

theorem p10300562883217 : Nat.Prime 10300562883217 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,3,139,171538817])
    ⟨p2,p2,p2,p2,p3,p3,p3,p139,p171538817,True.intro⟩ (by decide +kernel)

theorem p10300562883551 : Nat.Prime 10300562883551 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,5,31,11423,581767])
    ⟨p2,p5,p5,p31,p11423,p581767,True.intro⟩ (by decide +kernel)

theorem p10300678348897 : Nat.Prime 10300678348897 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,3,13,2751249559])
    ⟨p2,p2,p2,p2,p2,p3,p3,p13,p2751249559,True.intro⟩ (by decide +kernel)

theorem p10300678358857 : Nat.Prime 10300678358857 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,139,41039,75239])
    ⟨p2,p2,p2,p3,p139,p41039,p75239,True.intro⟩ (by decide +kernel)

theorem p10300678403131 : Nat.Prime 10300678403131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,269,425472053])
    ⟨p2,p3,p3,p5,p269,p425472053,True.intro⟩ (by decide +kernel)

theorem p10300678406371 : Nat.Prime 10300678406371 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,3,5,11,239,43534417])
    ⟨p2,p3,p3,p5,p11,p239,p43534417,True.intro⟩ (by decide +kernel)

theorem p10300678422491 : Nat.Prime 10300678422491 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,761,15817,85577])
    ⟨p2,p5,p761,p15817,p85577,True.intro⟩ (by decide +kernel)

theorem p10300678422943 : Nat.Prime 10300678422943 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,461,743,5012159])
    ⟨p2,p3,p461,p743,p5012159,True.intro⟩ (by decide +kernel)

theorem p10300678423481 : Nat.Prime 10300678423481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,257516960587])
    ⟨p2,p2,p2,p5,p257516960587,True.intro⟩ (by decide +kernel)

theorem p10300678423963 : Nat.Prime 10300678423963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,887,1935490121])
    ⟨p2,p3,p887,p1935490121,True.intro⟩ (by decide +kernel)

theorem p10300948009721 : Nat.Prime 10300948009721 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,68443,3762601])
    ⟨p2,p2,p2,p5,p68443,p3762601,True.intro⟩ (by decide +kernel)

theorem p10300948017457 : Nat.Prime 10300948017457 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,677,316991261])
    ⟨p2,p2,p2,p2,p3,p677,p316991261,True.intro⟩ (by decide +kernel)

theorem p10300948019863 : Nat.Prime 10300948019863 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,31,55381440967])
    ⟨p2,p3,p31,p55381440967,True.intro⟩ (by decide +kernel)

theorem p10300948020787 : Nat.Prime 10300948020787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,827,2075966953])
    ⟨p2,p3,p827,p2075966953,True.intro⟩ (by decide +kernel)

theorem p10300948020907 : Nat.Prime 10300948020907 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,199,223,337,114799])
    ⟨p2,p3,p199,p223,p337,p114799,True.intro⟩ (by decide +kernel)

theorem p10300948021033 : Nat.Prime 10300948021033 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,313,463,1709,1733])
    ⟨p2,p2,p2,p3,p313,p463,p1709,p1733,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3220000

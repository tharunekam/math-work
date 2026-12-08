import AllSquareTriples
import TripleFullP000
import TripleFullP107
import TripleFullP135
import TripleFullP101
import TripleFullP125
import TripleFullP008
import TripleFullP110
import TripleFullP002
import TripleFullP049
import TripleFullP009
import TripleFullP013
import TripleFullP025
import TripleFullP064
import TripleFullP117
import TripleFullP124
import TripleFullP142
import TripleFullP001
import TripleFullP033
import TripleFullP022
import TripleFullP055
import TripleFullP128
import TripleFullP059
import TripleFullP069
import TripleFullP113
import TripleFullP133
import TripleFullP085
import TripleFullP139
import TripleFullP111
import TripleFullP011
import TripleFullP029
import TripleFullP003
import TripleFullP089
import TripleFullP098
import TripleFullP082
import TripleFullP066
import TripleFullP006
import TripleFullP103
import TripleFullP018
import TripleFullP126
import TripleFullP079
import TripleFullP131
import TripleFullP012
import TripleFullP057
import TripleFullP068
import TripleFullP097
import TripleFullP127
import TripleFullP105
import TripleFullP122
import TripleFullP031
import TripleFullP061
import TripleFullP076
import TripleFullP100
import TripleFullP114
import TripleFullP004
import TripleFullP050
import TripleFullP030
import TripleFullP129
import TripleFullP051
import TripleFullP017
import TripleFullP096
import TripleFullP140
import TripleFullP123
import TripleFullP086
import TripleFullP005
import TripleFullP075
import TripleFullP023
import TripleFullP137
import TripleFullP132
import TripleFullP108
import TripleFullP136
import TripleFullP092
import TripleFullP027
import TripleFullP043
import TripleFullP119
import TripleFullP120
import TripleFullP093
import TripleFullP014
import TripleFullP042
import TripleFullP071
import TripleFullP035
import TripleFullP062
import TripleFullP088
import TripleFullP077
import TripleFullP073

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240247477503 : Nat.Prime 10240247477503 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,7,7,7,7,236944039])
    ⟨p2,p3,p3,p7,p7,p7,p7,p236944039,True.intro⟩ (by decide +kernel)

theorem p10240247478479 : Nat.Prime 10240247478479 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,17,301183749367])
    ⟨p2,p17,p301183749367,True.intro⟩ (by decide +kernel)

theorem p10240247498069 : Nat.Prime 10240247498069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,29,181,69674819])
    ⟨p2,p2,p7,p29,p181,p69674819,True.intro⟩ (by decide +kernel)

theorem p10240247536853 : Nat.Prime 10240247536853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,233,10987390061])
    ⟨p2,p2,p233,p10987390061,True.intro⟩ (by decide +kernel)

theorem p10240247544589 : Nat.Prime 10240247544589 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,284451320683])
    ⟨p2,p2,p3,p3,p284451320683,True.intro⟩ (by decide +kernel)

theorem p10240247545757 : Nat.Prime 10240247545757 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,6323,404880893])
    ⟨p2,p2,p6323,p404880893,True.intro⟩ (by decide +kernel)

theorem p10240247549501 : Nat.Prime 10240247549501 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,5,83,1297,190249])
    ⟨p2,p2,p5,p5,p5,p83,p1297,p190249,True.intro⟩ (by decide +kernel)

theorem p10240247562317 : Nat.Prime 10240247562317 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7507,11383,29959])
    ⟨p2,p2,p7507,p11383,p29959,True.intro⟩ (by decide +kernel)

theorem p10240247565277 : Nat.Prime 10240247565277 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,23,197,283,665501])
    ⟨p2,p2,p3,p23,p197,p283,p665501,True.intro⟩ (by decide +kernel)

theorem p10240247565341 : Nat.Prime 10240247565341 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,13,41,73894123])
    ⟨p2,p2,p5,p13,p13,p41,p73894123,True.intro⟩ (by decide +kernel)

theorem p10240247565349 : Nat.Prime 10240247565349 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,17,29,1730941103])
    ⟨p2,p2,p3,p17,p29,p1730941103,True.intro⟩ (by decide +kernel)

theorem p10240247565421 : Nat.Prime 10240247565421 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,19,8982673303])
    ⟨p2,p2,p3,p5,p19,p8982673303,True.intro⟩ (by decide +kernel)

theorem p10240247565727 : Nat.Prime 10240247565727 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,131,13028304791])
    ⟨p2,p3,p131,p13028304791,True.intro⟩ (by decide +kernel)

theorem p10240247566463 : Nat.Prime 10240247566463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120123783231])
    ⟨p2,p5120123783231,True.intro⟩ (by decide +kernel)

theorem p10240247568311 : Nat.Prime 10240247568311 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,53,367,967,54443])
    ⟨p2,p5,p53,p367,p967,p54443,True.intro⟩ (by decide +kernel)

theorem p10240247573261 : Nat.Prime 10240247573261 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,71,24953,289001])
    ⟨p2,p2,p5,p71,p24953,p289001,True.intro⟩ (by decide +kernel)

theorem p10240247585933 : Nat.Prime 10240247585933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,28132548313])
    ⟨p2,p2,p7,p13,p28132548313,True.intro⟩ (by decide +kernel)

theorem p10240247615449 : Nat.Prime 10240247615449 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,417113,1022929])
    ⟨p2,p2,p2,p3,p417113,p1022929,True.intro⟩ (by decide +kernel)

theorem p10240247653183 : Nat.Prime 10240247653183 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,23,37,668510749])
    ⟨p2,p3,p3,p23,p37,p668510749,True.intro⟩ (by decide +kernel)

theorem p10240247678813 : Nat.Prime 10240247678813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,134740101037])
    ⟨p2,p2,p19,p134740101037,True.intro⟩ (by decide +kernel)

theorem p10240247705873 : Nat.Prime 10240247705873 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,83,1229,6274231])
    ⟨p2,p2,p2,p2,p83,p1229,p6274231,True.intro⟩ (by decide +kernel)

theorem p10240247741047 : Nat.Prime 10240247741047 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706707956841])
    ⟨p2,p3,p1706707956841,True.intro⟩ (by decide +kernel)

theorem p10240247795303 : Nat.Prime 10240247795303 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,31,47,502022149])
    ⟨p2,p7,p31,p47,p502022149,True.intro⟩ (by decide +kernel)

theorem p10240247880127 : Nat.Prime 10240247880127 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,3,11,131,9491,41597])
    ⟨p2,p3,p3,p11,p131,p9491,p41597,True.intro⟩ (by decide +kernel)

theorem p10240247883127 : Nat.Prime 10240247883127 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,73,2069,11299933])
    ⟨p2,p3,p73,p2069,p11299933,True.intro⟩ (by decide +kernel)

theorem p10240247883169 : Nat.Prime 10240247883169 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,3,907,39202223])
    ⟨p2,p2,p2,p2,p2,p3,p3,p907,p39202223,True.intro⟩ (by decide +kernel)

theorem p10240247908069 : Nat.Prime 10240247908069 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,17,23,523,4173023])
    ⟨p2,p2,p3,p17,p23,p523,p4173023,True.intro⟩ (by decide +kernel)

theorem p10240247937001 : Nat.Prime 10240247937001 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,3,5,5,5,61,73,766543])
    ⟨p2,p2,p2,p3,p5,p5,p5,p61,p73,p766543,True.intro⟩ (by decide +kernel)

theorem p10240247957021 : Nat.Prime 10240247957021 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,4703,108869317])
    ⟨p2,p2,p5,p4703,p108869317,True.intro⟩ (by decide +kernel)

theorem p10240247991739 : Nat.Prime 10240247991739 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,109,131,6701,17837])
    ⟨p2,p3,p109,p131,p6701,p17837,True.intro⟩ (by decide +kernel)

theorem p10240248024907 : Nat.Prime 10240248024907 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,101,16898099051])
    ⟨p2,p3,p101,p16898099051,True.intro⟩ (by decide +kernel)

theorem p10240248025061 : Nat.Prime 10240248025061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,227,719,3137081])
    ⟨p2,p2,p5,p227,p719,p3137081,True.intro⟩ (by decide +kernel)

theorem p10240248025193 : Nat.Prime 10240248025193 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,881,1452929629])
    ⟨p2,p2,p2,p881,p1452929629,True.intro⟩ (by decide +kernel)

theorem p10240248025247 : Nat.Prime 10240248025247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,71,72114422713])
    ⟨p2,p71,p72114422713,True.intro⟩ (by decide +kernel)

theorem p10240248025297 : Nat.Prime 10240248025297 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,2,3,3,19,10259,364829])
    ⟨p2,p2,p2,p2,p3,p3,p19,p10259,p364829,True.intro⟩ (by decide +kernel)

theorem p10240248025313 : Nat.Prime 10240248025313 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,346651,923141])
    ⟨p2,p2,p2,p2,p2,p346651,p923141,True.intro⟩ (by decide +kernel)

theorem p10240248025331 : Nat.Prime 10240248025331 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,73,14027737021])
    ⟨p2,p5,p73,p14027737021,True.intro⟩ (by decide +kernel)

theorem p10240248025369 : Nat.Prime 10240248025369 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,3,3,3,17,23,1237,10891])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p17,p23,p1237,p10891,True.intro⟩ (by decide +kernel)

theorem p10240248025417 : Nat.Prime 10240248025417 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,11329,37662371])
    ⟨p2,p2,p2,p3,p11329,p37662371,True.intro⟩ (by decide +kernel)

theorem p10240248027857 : Nat.Prime 10240248027857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,7,11,1213,6852341])
    ⟨p2,p2,p2,p2,p7,p11,p1213,p6852341,True.intro⟩ (by decide +kernel)

theorem p10240248032033 : Nat.Prime 10240248032033 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,17,18823985353])
    ⟨p2,p2,p2,p2,p2,p17,p18823985353,True.intro⟩ (by decide +kernel)

theorem p10240248079129 : Nat.Prime 10240248079129 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,137,601,709,7309])
    ⟨p2,p2,p2,p3,p137,p601,p709,p7309,True.intro⟩ (by decide +kernel)

theorem p10240248079571 : Nat.Prime 10240248079571 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,37,179,154616459])
    ⟨p2,p5,p37,p179,p154616459,True.intro⟩ (by decide +kernel)

theorem p10240248146671 : Nat.Prime 10240248146671 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,23,4946979781])
    ⟨p2,p3,p3,p5,p23,p4946979781,True.intro⟩ (by decide +kernel)

theorem p10240248261857 : Nat.Prime 10240248261857 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,320007758183])
    ⟨p2,p2,p2,p2,p2,p320007758183,True.intro⟩ (by decide +kernel)

theorem p10240248283849 : Nat.Prime 10240248283849 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,11,19,680505601])
    ⟨p2,p2,p2,p3,p3,p11,p19,p680505601,True.intro⟩ (by decide +kernel)

theorem p10240248306749 : Nat.Prime 10240248306749 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,109,46447,505669])
    ⟨p2,p2,p109,p46447,p505669,True.intro⟩ (by decide +kernel)

theorem p10240248309541 : Nat.Prime 10240248309541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,17,10039459127])
    ⟨p2,p2,p3,p5,p17,p10039459127,True.intro⟩ (by decide +kernel)

theorem p10240248312121 : Nat.Prime 10240248312121 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,5,19,2081,2158259])
    ⟨p2,p2,p2,p3,p5,p19,p2081,p2158259,True.intro⟩ (by decide +kernel)

theorem p10240248313721 : Nat.Prime 10240248313721 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,256006207843])
    ⟨p2,p2,p2,p5,p256006207843,True.intro⟩ (by decide +kernel)

theorem p10240248327277 : Nat.Prime 10240248327277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,1279,60654917])
    ⟨p2,p2,p3,p11,p1279,p60654917,True.intro⟩ (by decide +kernel)

theorem p10240248330133 : Nat.Prime 10240248330133 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,19,53,847422073])
    ⟨p2,p2,p3,p19,p53,p847422073,True.intro⟩ (by decide +kernel)

theorem p10240248330421 : Nat.Prime 10240248330421 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,313,2683,203233])
    ⟨p2,p2,p3,p5,p313,p2683,p203233,True.intro⟩ (by decide +kernel)

theorem p10240248342859 : Nat.Prime 10240248342859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,719,43541,54517])
    ⟨p2,p3,p719,p43541,p54517,True.intro⟩ (by decide +kernel)

theorem p10240248351017 : Nat.Prime 10240248351017 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,29,44139001513])
    ⟨p2,p2,p2,p29,p44139001513,True.intro⟩ (by decide +kernel)

theorem p10240248360803 : Nat.Prime 10240248360803 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,419,56929,214651])
    ⟨p2,p419,p56929,p214651,True.intro⟩ (by decide +kernel)

theorem p10240248376661 : Nat.Prime 10240248376661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,16451,31123483])
    ⟨p2,p2,p5,p16451,p31123483,True.intro⟩ (by decide +kernel)

theorem p10240248389549 : Nat.Prime 10240248389549 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560062097387])
    ⟨p2,p2,p2560062097387,True.intro⟩ (by decide +kernel)

theorem p10240248394361 : Nat.Prime 10240248394361 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,41,6244053899])
    ⟨p2,p2,p2,p5,p41,p6244053899,True.intro⟩ (by decide +kernel)

theorem p10240248394861 : Nat.Prime 10240248394861 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,11,2143,7240097])
    ⟨p2,p2,p3,p5,p11,p2143,p7240097,True.intro⟩ (by decide +kernel)

theorem p10240248396941 : Nat.Prime 10240248396941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,61,8393646227])
    ⟨p2,p2,p5,p61,p8393646227,True.intro⟩ (by decide +kernel)

theorem p10240248396953 : Nat.Prime 10240248396953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,29,3461,1821893])
    ⟨p2,p2,p2,p7,p29,p3461,p1821893,True.intro⟩ (by decide +kernel)

theorem p10240248397157 : Nat.Prime 10240248397157 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560062099289])
    ⟨p2,p2,p2560062099289,True.intro⟩ (by decide +kernel)

theorem p10240248397529 : Nat.Prime 10240248397529 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,257,26713,186451])
    ⟨p2,p2,p2,p257,p26713,p186451,True.intro⟩ (by decide +kernel)

theorem p10240248397801 : Nat.Prime 10240248397801 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,3,5,5,17067080663])
    ⟨p2,p2,p2,p3,p5,p5,p17067080663,True.intro⟩ (by decide +kernel)

theorem p10240248397987 : Nat.Prime 10240248397987 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,568902688777])
    ⟨p2,p3,p3,p568902688777,True.intro⟩ (by decide +kernel)

theorem p10240248398503 : Nat.Prime 10240248398503 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,53,59,2729,199999])
    ⟨p2,p3,p53,p59,p2729,p199999,True.intro⟩ (by decide +kernel)

theorem p10240248398537 : Nat.Prime 10240248398537 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,98463926909])
    ⟨p2,p2,p2,p13,p98463926909,True.intro⟩ (by decide +kernel)

theorem p10240248400351 : Nat.Prime 10240248400351 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,5,233,292997093])
    ⟨p2,p3,p5,p5,p233,p292997093,True.intro⟩ (by decide +kernel)

theorem p10240248426029 : Nat.Prime 10240248426029 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,23,31,491,2389,3061])
    ⟨p2,p2,p23,p31,p491,p2389,p3061,True.intro⟩ (by decide +kernel)

theorem p10240248450073 : Nat.Prime 10240248450073 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426677018753])
    ⟨p2,p2,p2,p3,p426677018753,True.intro⟩ (by decide +kernel)

theorem p10240248513893 : Nat.Prime 10240248513893 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,283,499,18128569])
    ⟨p2,p2,p283,p499,p18128569,True.intro⟩ (by decide +kernel)

theorem p10240248539489 : Nat.Prime 10240248539489 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,11,31,25423,36913])
    ⟨p2,p2,p2,p2,p2,p11,p31,p25423,p36913,True.intro⟩ (by decide +kernel)

theorem p10240248572647 : Nat.Prime 10240248572647 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,331,42697,120763])
    ⟨p2,p3,p331,p42697,p120763,True.intro⟩ (by decide +kernel)

theorem p10240248580543 : Nat.Prime 10240248580543 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,23,2748322217])
    ⟨p2,p3,p3,p3,p3,p23,p2748322217,True.intro⟩ (by decide +kernel)

theorem p10240248580993 : Nat.Prime 10240248580993 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,2,2,3,3,41,109,1989059])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p41,p109,p1989059,True.intro⟩ (by decide +kernel)

theorem p10240248627377 : Nat.Prime 10240248627377 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,211,3033249001])
    ⟨p2,p2,p2,p2,p211,p3033249001,True.intro⟩ (by decide +kernel)

theorem p10240248627877 : Nat.Prime 10240248627877 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,23,101,367350001])
    ⟨p2,p2,p3,p23,p101,p367350001,True.intro⟩ (by decide +kernel)

theorem p10240248628453 : Nat.Prime 10240248628453 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,42239,20202989])
    ⟨p2,p2,p3,p42239,p20202989,True.intro⟩ (by decide +kernel)

theorem p10240248629929 : Nat.Prime 10240248629929 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,47,149,60927749])
    ⟨p2,p2,p2,p3,p47,p149,p60927749,True.intro⟩ (by decide +kernel)

theorem p10240248631181 : Nat.Prime 10240248631181 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,17,61,493743907])
    ⟨p2,p2,p5,p17,p61,p493743907,True.intro⟩ (by decide +kernel)

theorem p10240248631699 : Nat.Prime 10240248631699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,568902701761])
    ⟨p2,p3,p3,p568902701761,True.intro⟩ (by decide +kernel)

theorem p10240248633299 : Nat.Prime 10240248633299 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,409,12703,985487])
    ⟨p2,p409,p12703,p985487,True.intro⟩ (by decide +kernel)

theorem p10240248633731 : Nat.Prime 10240248633731 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,17,563,106992463])
    ⟨p2,p5,p17,p563,p106992463,True.intro⟩ (by decide +kernel)

theorem p10240248634129 : Nat.Prime 10240248634129 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,41,79,211,104053])
    ⟨p2,p2,p2,p2,p3,p3,p41,p79,p211,p104053,True.intro⟩ (by decide +kernel)

theorem p10240248634289 : Nat.Prime 10240248634289 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,29,18287,1206841])
    ⟨p2,p2,p2,p2,p29,p18287,p1206841,True.intro⟩ (by decide +kernel)

theorem p10240248638297 : Nat.Prime 10240248638297 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,89,14382371683])
    ⟨p2,p2,p2,p89,p14382371683,True.intro⟩ (by decide +kernel)

theorem p10240248638467 : Nat.Prime 10240248638467 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,11,62983,117307])
    ⟨p2,p3,p3,p7,p11,p62983,p117307,True.intro⟩ (by decide +kernel)

theorem p10240248638731 : Nat.Prime 10240248638731 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,11,19,181,1319,6841])
    ⟨p2,p3,p5,p11,p19,p181,p1319,p6841,True.intro⟩ (by decide +kernel)

theorem p10240248648083 : Nat.Prime 10240248648083 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,555589,9215669])
    ⟨p2,p555589,p9215669,True.intro⟩ (by decide +kernel)

theorem p10240248648101 : Nat.Prime 10240248648101 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,102402486481])
    ⟨p2,p2,p5,p5,p102402486481,True.intro⟩ (by decide +kernel)

theorem p10240248654413 : Nat.Prime 10240248654413 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,7,365723166229])
    ⟨p2,p2,p7,p365723166229,True.intro⟩ (by decide +kernel)

theorem p10240248663929 : Nat.Prime 10240248663929 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,89,6211,2315629])
    ⟨p2,p2,p2,p89,p6211,p2315629,True.intro⟩ (by decide +kernel)

theorem p10240248664307 : Nat.Prime 10240248664307 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,79,40693,1592699])
    ⟨p2,p79,p40693,p1592699,True.intro⟩ (by decide +kernel)

theorem p10240248670703 : Nat.Prime 10240248670703 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,23,1543,144273559])
    ⟨p2,p23,p1543,p144273559,True.intro⟩ (by decide +kernel)

theorem p10240248673729 : Nat.Prime 10240248673729 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,3,3,19,29,32265353])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p19,p29,p32265353,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

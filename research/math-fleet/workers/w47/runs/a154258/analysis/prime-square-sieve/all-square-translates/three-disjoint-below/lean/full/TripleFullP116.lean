import AllSquareTriples
import TripleFullP000
import TripleFullP072
import TripleFullP107
import TripleFullP046
import TripleFullP095
import TripleFullP002
import TripleFullP070
import TripleFullP083
import TripleFullP088
import TripleFullP099
import TripleFullP077
import TripleFullP078
import TripleFullP069
import TripleFullP087
import TripleFullP001
import TripleFullP052
import TripleFullP086
import TripleFullP017
import TripleFullP034
import TripleFullP061
import TripleFullP003
import TripleFullP045
import TripleFullP055
import TripleFullP109
import TripleFullP008
import TripleFullP105
import TripleFullP063
import TripleFullP018
import TripleFullP030
import TripleFullP039
import TripleFullP092
import TripleFullP005
import TripleFullP048
import TripleFullP093
import TripleFullP031
import TripleFullP100
import TripleFullP009
import TripleFullP081
import TripleFullP113
import TripleFullP084
import TripleFullP106
import TripleFullP004
import TripleFullP022
import TripleFullP085
import TripleFullP056
import TripleFullP062
import TripleFullP097
import TripleFullP067
import TripleFullP049
import TripleFullP016
import TripleFullP041
import TripleFullP074
import TripleFullP089
import TripleFullP082
import TripleFullP079
import TripleFullP057
import TripleFullP026
import TripleFullP020
import TripleFullP012
import TripleFullP066
import TripleFullP075
import TripleFullP043
import TripleFullP080

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p1168418437 : Nat.Prime 1168418437 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,73,1333811])
    ⟨p2,p2,p3,p73,p1333811,True.intro⟩ (by decide +kernel)

theorem p1168440337 : Nat.Prime 1168440337 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,2,2,3,3,3,7,67,73,79])
    ⟨p2,p2,p2,p2,p3,p3,p3,p7,p67,p73,p79,True.intro⟩ (by decide +kernel)

theorem p1168951867 : Nat.Prime 1168951867 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,194825311])
    ⟨p2,p3,p194825311,True.intro⟩ (by decide +kernel)

theorem p1170344933 : Nat.Prime 1170344933 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,43,47,144773])
    ⟨p2,p2,p43,p47,p144773,True.intro⟩ (by decide +kernel)

theorem p1170590441 : Nat.Prime 1170590441 :=
  prime_packet (g:=6) (width:=32) (qs:=[2,2,2,5,29264761])
    ⟨p2,p2,p2,p5,p29264761,True.intro⟩ (by decide +kernel)

theorem p1171125317 : Nat.Prime 1171125317 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,23,31,283,1451])
    ⟨p2,p2,p23,p31,p283,p1451,True.intro⟩ (by decide +kernel)

theorem p1171648837 : Nat.Prime 1171648837 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,3,29,1122269])
    ⟨p2,p2,p3,p3,p29,p1122269,True.intro⟩ (by decide +kernel)

theorem p1175678947 : Nat.Prime 1175678947 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,3,13,5024269])
    ⟨p2,p3,p3,p13,p5024269,True.intro⟩ (by decide +kernel)

theorem p1177332361 : Nat.Prime 1177332361 :=
  prime_packet (g:=11) (width:=32) (qs:=[2,2,2,3,5,9811103])
    ⟨p2,p2,p2,p3,p5,p9811103,True.intro⟩ (by decide +kernel)

theorem p1182203833 : Nat.Prime 1182203833 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,2,3,49258493])
    ⟨p2,p2,p2,p3,p49258493,True.intro⟩ (by decide +kernel)

theorem p1183045471 : Nat.Prime 1183045471 :=
  prime_packet (g:=12) (width:=32) (qs:=[2,3,5,17,2319697])
    ⟨p2,p3,p5,p17,p2319697,True.intro⟩ (by decide +kernel)

theorem p1185187313 : Nat.Prime 1185187313 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,2,29,2554283])
    ⟨p2,p2,p2,p2,p29,p2554283,True.intro⟩ (by decide +kernel)

theorem p1188537781 : Nat.Prime 1188537781 :=
  prime_packet (g:=13) (width:=32) (qs:=[2,2,3,5,19,1042577])
    ⟨p2,p2,p3,p5,p19,p1042577,True.intro⟩ (by decide +kernel)

theorem p1194623483 : Nat.Prime 1194623483 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,13,13,83,97,439])
    ⟨p2,p13,p13,p83,p97,p439,True.intro⟩ (by decide +kernel)

theorem p1196313257 : Nat.Prime 1196313257 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,17,8796421])
    ⟨p2,p2,p2,p17,p8796421,True.intro⟩ (by decide +kernel)

theorem p1210404103 : Nat.Prime 1210404103 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,3,863,233759])
    ⟨p2,p3,p863,p233759,True.intro⟩ (by decide +kernel)

theorem p1211026489 : Nat.Prime 1211026489 :=
  prime_packet (g:=17) (width:=32) (qs:=[2,2,2,3,7,7208491])
    ⟨p2,p2,p2,p3,p7,p7208491,True.intro⟩ (by decide +kernel)

theorem p1211608759 : Nat.Prime 1211608759 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,19,643,16529])
    ⟨p2,p3,p19,p643,p16529,True.intro⟩ (by decide +kernel)

theorem p1222565807 : Nat.Prime 1222565807 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,7,11,137,57947])
    ⟨p2,p7,p11,p137,p57947,True.intro⟩ (by decide +kernel)

theorem p1225212539 : Nat.Prime 1225212539 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,11,109,510931])
    ⟨p2,p11,p109,p510931,True.intro⟩ (by decide +kernel)

theorem p1226083423 : Nat.Prime 1226083423 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,204347237])
    ⟨p2,p3,p204347237,True.intro⟩ (by decide +kernel)

theorem p1227838459 : Nat.Prime 1227838459 :=
  prime_packet (g:=7) (width:=32) (qs:=[2,3,7,11,1151,2309])
    ⟨p2,p3,p7,p11,p1151,p2309,True.intro⟩ (by decide +kernel)

theorem p1232280323 : Nat.Prime 1232280323 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,7,7,7,13,138179])
    ⟨p2,p7,p7,p7,p13,p138179,True.intro⟩ (by decide +kernel)

theorem p1238230223 : Nat.Prime 1238230223 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2141,289171])
    ⟨p2,p2141,p289171,True.intro⟩ (by decide +kernel)

theorem p1243677629 : Nat.Prime 1243677629 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,310919407])
    ⟨p2,p2,p310919407,True.intro⟩ (by decide +kernel)

theorem p1249110899 : Nat.Prime 1249110899 :=
  prime_packet (g:=6) (width:=32) (qs:=[2,7,37,389,6199])
    ⟨p2,p7,p37,p389,p6199,True.intro⟩ (by decide +kernel)

theorem p1251242969 : Nat.Prime 1251242969 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,156405371])
    ⟨p2,p2,p2,p156405371,True.intro⟩ (by decide +kernel)

theorem p1254000961 : Nat.Prime 1254000961 :=
  prime_packet (g:=7) (width:=32) (qs:=[2,2,2,2,2,2,3,3,3,5,145139])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p5,p145139,True.intro⟩ (by decide +kernel)

theorem p1255519721 : Nat.Prime 1255519721 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,5,7,13,131,2633])
    ⟨p2,p2,p2,p5,p7,p13,p131,p2633,True.intro⟩ (by decide +kernel)

theorem p1261109753 : Nat.Prime 1261109753 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,7,103,131,1669])
    ⟨p2,p2,p2,p7,p103,p131,p1669,True.intro⟩ (by decide +kernel)

theorem p1261123433 : Nat.Prime 1261123433 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,271,581699])
    ⟨p2,p2,p2,p271,p581699,True.intro⟩ (by decide +kernel)

theorem p1263281377 : Nat.Prime 1263281377 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,2,2,2,3,7,107,17569])
    ⟨p2,p2,p2,p2,p2,p3,p7,p107,p17569,True.intro⟩ (by decide +kernel)

theorem p1264218217 : Nat.Prime 1264218217 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,2,3,1163,45293])
    ⟨p2,p2,p2,p3,p1163,p45293,True.intro⟩ (by decide +kernel)

theorem p1271785891 : Nat.Prime 1271785891 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,5,487,87049])
    ⟨p2,p3,p5,p487,p87049,True.intro⟩ (by decide +kernel)

theorem p1275220319 : Nat.Prime 1275220319 :=
  prime_packet (g:=7) (width:=32) (qs:=[2,37,17232707])
    ⟨p2,p37,p17232707,True.intro⟩ (by decide +kernel)

theorem p1279081487 : Nat.Prime 1279081487 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,3613,177011])
    ⟨p2,p3613,p177011,True.intro⟩ (by decide +kernel)

theorem p1279357273 : Nat.Prime 1279357273 :=
  prime_packet (g:=7) (width:=32) (qs:=[2,2,2,3,3,29,612719])
    ⟨p2,p2,p2,p3,p3,p29,p612719,True.intro⟩ (by decide +kernel)

theorem p1280026399 : Nat.Prime 1280026399 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,7,1783,17093])
    ⟨p2,p3,p7,p1783,p17093,True.intro⟩ (by decide +kernel)

theorem p1285166941 : Nat.Prime 1285166941 :=
  prime_packet (g:=13) (width:=32) (qs:=[2,2,3,5,21419449])
    ⟨p2,p2,p3,p5,p21419449,True.intro⟩ (by decide +kernel)

theorem p1285195981 : Nat.Prime 1285195981 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,5,21419933])
    ⟨p2,p2,p3,p5,p21419933,True.intro⟩ (by decide +kernel)

theorem p1289674709 : Nat.Prime 1289674709 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,7,7,137,48029])
    ⟨p2,p2,p7,p7,p137,p48029,True.intro⟩ (by decide +kernel)

theorem p1289692427 : Nat.Prime 1289692427 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,11,58622383])
    ⟨p2,p11,p58622383,True.intro⟩ (by decide +kernel)

theorem p1292955953 : Nat.Prime 1292955953 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,2,29,397,7019])
    ⟨p2,p2,p2,p2,p29,p397,p7019,True.intro⟩ (by decide +kernel)

theorem p1292994641 : Nat.Prime 1292994641 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,2,5,7,2308919])
    ⟨p2,p2,p2,p2,p5,p7,p2308919,True.intro⟩ (by decide +kernel)

theorem p1294589993 : Nat.Prime 1294589993 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,43,3763343])
    ⟨p2,p2,p2,p43,p3763343,True.intro⟩ (by decide +kernel)

theorem p1297847807 : Nat.Prime 1297847807 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,648923903])
    ⟨p2,p648923903,True.intro⟩ (by decide +kernel)

theorem p1300815247 : Nat.Prime 1300815247 :=
  prime_packet (g:=6) (width:=32) (qs:=[2,3,216802541])
    ⟨p2,p3,p216802541,True.intro⟩ (by decide +kernel)

theorem p1305458807 : Nat.Prime 1305458807 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,652729403])
    ⟨p2,p652729403,True.intro⟩ (by decide +kernel)

theorem p1305478379 : Nat.Prime 1305478379 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,113,5776453])
    ⟨p2,p113,p5776453,True.intro⟩ (by decide +kernel)

theorem p1306178669 : Nat.Prime 1306178669 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,67,4873801])
    ⟨p2,p2,p67,p4873801,True.intro⟩ (by decide +kernel)

theorem p1308848393 : Nat.Prime 1308848393 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,163606049])
    ⟨p2,p2,p2,p163606049,True.intro⟩ (by decide +kernel)

theorem p1309485011 : Nat.Prime 1309485011 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,5,17,17,149,3041])
    ⟨p2,p5,p17,p17,p149,p3041,True.intro⟩ (by decide +kernel)

theorem p1314170821 : Nat.Prime 1314170821 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,3,5,73,103,971])
    ⟨p2,p2,p3,p3,p5,p73,p103,p971,True.intro⟩ (by decide +kernel)

theorem p1315542649 : Nat.Prime 1315542649 :=
  prime_packet (g:=17) (width:=32) (qs:=[2,2,2,3,7,7830611])
    ⟨p2,p2,p2,p3,p7,p7830611,True.intro⟩ (by decide +kernel)

theorem p1322355337 : Nat.Prime 1322355337 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,2,3,17,17,83,2297])
    ⟨p2,p2,p2,p3,p17,p17,p83,p2297,True.intro⟩ (by decide +kernel)

theorem p1324734773 : Nat.Prime 1324734773 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,23,227,229,277])
    ⟨p2,p2,p23,p227,p229,p277,True.intro⟩ (by decide +kernel)

theorem p1327459039 : Nat.Prime 1327459039 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,221243173])
    ⟨p2,p3,p221243173,True.intro⟩ (by decide +kernel)

theorem p1329207049 : Nat.Prime 1329207049 :=
  prime_packet (g:=19) (width:=32) (qs:=[2,2,2,3,3,13,1420093])
    ⟨p2,p2,p2,p3,p3,p13,p1420093,True.intro⟩ (by decide +kernel)

theorem p1338619421 : Nat.Prime 1338619421 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,5,2791,23981])
    ⟨p2,p2,p5,p2791,p23981,True.intro⟩ (by decide +kernel)

theorem p1341761843 : Nat.Prime 1341761843 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,103,6513407])
    ⟨p2,p103,p6513407,True.intro⟩ (by decide +kernel)

theorem p1344560419 : Nat.Prime 1344560419 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,3,3,3673,6779])
    ⟨p2,p3,p3,p3,p3673,p6779,True.intro⟩ (by decide +kernel)

theorem p1345974221 : Nat.Prime 1345974221 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,5,53,743,1709])
    ⟨p2,p2,p5,p53,p743,p1709,True.intro⟩ (by decide +kernel)

theorem p1347411059 : Nat.Prime 1347411059 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,7,17,17,333023])
    ⟨p2,p7,p17,p17,p333023,True.intro⟩ (by decide +kernel)

theorem p1348435483 : Nat.Prime 1348435483 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,3,401,560447])
    ⟨p2,p3,p401,p560447,True.intro⟩ (by decide +kernel)

theorem p1348856441 : Nat.Prime 1348856441 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,5,33721411])
    ⟨p2,p2,p2,p5,p33721411,True.intro⟩ (by decide +kernel)

theorem p1350589921 : Nat.Prime 1350589921 :=
  prime_packet (g:=11) (width:=32) (qs:=[2,2,2,2,2,3,5,19,148091])
    ⟨p2,p2,p2,p2,p2,p3,p5,p19,p148091,True.intro⟩ (by decide +kernel)

theorem p1351338277 : Nat.Prime 1351338277 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,3,67,733,2293])
    ⟨p2,p2,p3,p67,p733,p2293,True.intro⟩ (by decide +kernel)

theorem p1353466061 : Nat.Prime 1353466061 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,5,83,815341])
    ⟨p2,p2,p5,p83,p815341,True.intro⟩ (by decide +kernel)

theorem p1361010193 : Nat.Prime 1361010193 :=
  prime_packet (g:=15) (width:=32) (qs:=[2,2,2,2,3,28354379])
    ⟨p2,p2,p2,p2,p3,p28354379,True.intro⟩ (by decide +kernel)

theorem p1367574701 : Nat.Prime 1367574701 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,5,5,73,187339])
    ⟨p2,p2,p5,p5,p73,p187339,True.intro⟩ (by decide +kernel)

theorem p1371579047 : Nat.Prime 1371579047 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,109,409,15383])
    ⟨p2,p109,p409,p15383,True.intro⟩ (by decide +kernel)

theorem p1371976129 : Nat.Prime 1371976129 :=
  prime_packet (g:=7) (width:=32) (qs:=[2,2,2,2,2,2,3,3,23,103561])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p23,p103561,True.intro⟩ (by decide +kernel)

theorem p1379361803 : Nat.Prime 1379361803 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,7,13,31,244481])
    ⟨p2,p7,p13,p31,p244481,True.intro⟩ (by decide +kernel)

theorem p1386435097 : Nat.Prime 1386435097 :=
  prime_packet (g:=7) (width:=32) (qs:=[2,2,2,3,3,3,1019,6299])
    ⟨p2,p2,p2,p3,p3,p3,p1019,p6299,True.intro⟩ (by decide +kernel)

theorem p1389817151 : Nat.Prime 1389817151 :=
  prime_packet (g:=13) (width:=32) (qs:=[2,5,5,17,1635079])
    ⟨p2,p5,p5,p17,p1635079,True.intro⟩ (by decide +kernel)

theorem p1391374783 : Nat.Prime 1391374783 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,3,7,11042657])
    ⟨p2,p3,p3,p7,p11042657,True.intro⟩ (by decide +kernel)

theorem p1392877867 : Nat.Prime 1392877867 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,232146311])
    ⟨p2,p3,p232146311,True.intro⟩ (by decide +kernel)

theorem p1395890053 : Nat.Prime 1395890053 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,677,171823])
    ⟨p2,p2,p3,p677,p171823,True.intro⟩ (by decide +kernel)

theorem p1403532023 : Nat.Prime 1403532023 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,149,4709839])
    ⟨p2,p149,p4709839,True.intro⟩ (by decide +kernel)

theorem p1403535629 : Nat.Prime 1403535629 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,11,11,2899867])
    ⟨p2,p2,p11,p11,p2899867,True.intro⟩ (by decide +kernel)

theorem p1403542177 : Nat.Prime 1403542177 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,2,2,2,2,3,41,356591])
    ⟨p2,p2,p2,p2,p2,p3,p41,p356591,True.intro⟩ (by decide +kernel)

theorem p1404323423 : Nat.Prime 1404323423 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,702161711])
    ⟨p2,p702161711,True.intro⟩ (by decide +kernel)

theorem p1406251909 : Nat.Prime 1406251909 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,3,3,383,33997])
    ⟨p2,p2,p3,p3,p3,p383,p33997,True.intro⟩ (by decide +kernel)

theorem p1414436239 : Nat.Prime 1414436239 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,3,3,43,89,20533])
    ⟨p2,p3,p3,p43,p89,p20533,True.intro⟩ (by decide +kernel)

theorem p1415178703 : Nat.Prime 1415178703 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,3,3,3,3,7,7,17,10487])
    ⟨p2,p3,p3,p3,p3,p7,p7,p17,p10487,True.intro⟩ (by decide +kernel)

theorem p1417542299 : Nat.Prime 1417542299 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,37,19155977])
    ⟨p2,p37,p19155977,True.intro⟩ (by decide +kernel)

theorem p1417558349 : Nat.Prime 1417558349 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,479,739853])
    ⟨p2,p2,p479,p739853,True.intro⟩ (by decide +kernel)

theorem p1419098003 : Nat.Prime 1419098003 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,7,53,1912531])
    ⟨p2,p7,p53,p1912531,True.intro⟩ (by decide +kernel)

theorem p1420688947 : Nat.Prime 1420688947 :=
  prime_packet (g:=13) (width:=32) (qs:=[2,3,17,29,480287])
    ⟨p2,p3,p17,p29,p480287,True.intro⟩ (by decide +kernel)

theorem p1422245999 : Nat.Prime 1422245999 :=
  prime_packet (g:=11) (width:=32) (qs:=[2,711122999])
    ⟨p2,p711122999,True.intro⟩ (by decide +kernel)

theorem p1422676669 : Nat.Prime 1422676669 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,7,53,223,1433])
    ⟨p2,p2,p3,p7,p53,p223,p1433,True.intro⟩ (by decide +kernel)

theorem p1429403597 : Nat.Prime 1429403597 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,357350899])
    ⟨p2,p2,p357350899,True.intro⟩ (by decide +kernel)

theorem p1431839809 : Nat.Prime 1431839809 :=
  prime_packet (g:=19) (width:=32) (qs:=[2,2,2,2,2,2,3,3,3,7,118373])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p7,p118373,True.intro⟩ (by decide +kernel)

theorem p1435010573 : Nat.Prime 1435010573 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,23,83,187927])
    ⟨p2,p2,p23,p83,p187927,True.intro⟩ (by decide +kernel)

theorem p1441471099 : Nat.Prime 1441471099 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,67,3585749])
    ⟨p2,p3,p67,p3585749,True.intro⟩ (by decide +kernel)

theorem p1443952669 : Nat.Prime 1443952669 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,3,1399,86011])
    ⟨p2,p2,p3,p1399,p86011,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

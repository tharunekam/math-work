import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP092
import TripleFullP006
import TripleFullP073
import TripleFullP129
import TripleFullP084
import TripleFullP045
import TripleFullP097
import TripleFullP004
import TripleFullP072
import TripleFullP116
import TripleFullP088
import TripleFullP132
import TripleFullP109
import TripleFullP136
import TripleFullP011
import TripleFullP112
import TripleFullP031
import TripleFullP070
import TripleFullP018
import TripleFullP029
import TripleFullP002
import TripleFullP009
import TripleFullP123
import TripleFullP065
import TripleFullP069
import TripleFullP060
import TripleFullP089
import TripleFullP113
import TripleFullP119
import TripleFullP081
import TripleFullP049
import TripleFullP121
import TripleFullP025
import TripleFullP035
import TripleFullP079
import TripleFullP027
import TripleFullP098
import TripleFullP102
import TripleFullP128
import TripleFullP137
import TripleFullP131
import TripleFullP130
import TripleFullP008
import TripleFullP101
import TripleFullP014
import TripleFullP063
import TripleFullP124
import TripleFullP100
import TripleFullP090
import TripleFullP110
import TripleFullP042
import TripleFullP115
import TripleFullP134
import TripleFullP058
import TripleFullP020
import TripleFullP104
import TripleFullP118
import TripleFullP005
import TripleFullP046
import TripleFullP135
import TripleFullP019
import TripleFullP094
import TripleFullP007
import TripleFullP095
import TripleFullP032
import TripleFullP105
import TripleFullP111
import TripleFullP010
import TripleFullP133
import TripleFullP067
import TripleFullP080
import TripleFullP033
import TripleFullP138
import TripleFullP003
import TripleFullP023
import TripleFullP108
import TripleFullP013
import TripleFullP117
import TripleFullP026
import TripleFullP068
import TripleFullP075
import TripleFullP055
import TripleFullP044
import TripleFullP074
import TripleFullP122
import TripleFullP107
import TripleFullP052
import TripleFullP021
import TripleFullP083
import TripleFullP047
import TripleFullP099
import TripleFullP043
import TripleFullP125

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240438444367 : Nat.Prime 10240438444367 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,41,569,16882979])
    ⟨p2,p13,p41,p569,p16882979,True.intro⟩ (by decide +kernel)

theorem p10240438444451 : Nat.Prime 10240438444451 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,29,4621,1528321])
    ⟨p2,p5,p5,p29,p4621,p1528321,True.intro⟩ (by decide +kernel)

theorem p10240438449313 : Nat.Prime 10240438449313 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,35557077949])
    ⟨p2,p2,p2,p2,p2,p3,p3,p35557077949,True.intro⟩ (by decide +kernel)

theorem p10240438452289 : Nat.Prime 10240438452289 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,3,11,811,5978659])
    ⟨p2,p2,p2,p2,p2,p2,p3,p11,p811,p5978659,True.intro⟩ (by decide +kernel)

theorem p10240438453439 : Nat.Prime 10240438453439 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,138077,37082347])
    ⟨p2,p138077,p37082347,True.intro⟩ (by decide +kernel)

theorem p10240438453871 : Nat.Prime 10240438453871 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,5,283,2719,1330831])
    ⟨p2,p5,p283,p2719,p1330831,True.intro⟩ (by decide +kernel)

theorem p10240438570651 : Nat.Prime 10240438570651 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,5,5,17,1338619421])
    ⟨p2,p3,p3,p5,p5,p17,p1338619421,True.intro⟩ (by decide +kernel)

theorem p10240438601177 : Nat.Prime 10240438601177 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,103,173,10262359])
    ⟨p2,p2,p2,p7,p103,p173,p10262359,True.intro⟩ (by decide +kernel)

theorem p10240438615123 : Nat.Prime 10240438615123 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,100396457011])
    ⟨p2,p3,p17,p100396457011,True.intro⟩ (by decide +kernel)

theorem p10240438751227 : Nat.Prime 10240438751227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,37,47,327149663])
    ⟨p2,p3,p3,p37,p47,p327149663,True.intro⟩ (by decide +kernel)

theorem p10240438824383 : Nat.Prime 10240438824383 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,393863031707])
    ⟨p2,p13,p393863031707,True.intro⟩ (by decide +kernel)

theorem p10240438912247 : Nat.Prime 10240438912247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,9187,557333129])
    ⟨p2,p9187,p557333129,True.intro⟩ (by decide +kernel)

theorem p10240439011009 : Nat.Prime 10240439011009 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,2,2,2,3,49417,1079297])
    ⟨p2,p2,p2,p2,p2,p2,p3,p49417,p1079297,True.intro⟩ (by decide +kernel)

theorem p10240439054353 : Nat.Prime 10240439054353 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,13,23,17383,41047])
    ⟨p2,p2,p2,p2,p3,p13,p23,p17383,p41047,True.intro⟩ (by decide +kernel)

theorem p10240439055367 : Nat.Prime 10240439055367 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,37,431,1181,6971])
    ⟨p2,p3,p13,p37,p431,p1181,p6971,True.intro⟩ (by decide +kernel)

theorem p10240439057987 : Nat.Prime 10240439057987 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,31,7181233561])
    ⟨p2,p23,p31,p7181233561,True.intro⟩ (by decide +kernel)

theorem p10240439062043 : Nat.Prime 10240439062043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,693809,1054267])
    ⟨p2,p7,p693809,p1054267,True.intro⟩ (by decide +kernel)

theorem p10240439063027 : Nat.Prime 10240439063027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,444677,11514469])
    ⟨p2,p444677,p11514469,True.intro⟩ (by decide +kernel)

theorem p10240439090951 : Nat.Prime 10240439090951 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,5,5,331,618757649])
    ⟨p2,p5,p5,p331,p618757649,True.intro⟩ (by decide +kernel)

theorem p10240439097703 : Nat.Prime 10240439097703 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,61,2543576527])
    ⟨p2,p3,p11,p61,p2543576527,True.intro⟩ (by decide +kernel)

theorem p10240439100719 : Nat.Prime 10240439100719 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,47,83,359,3656101])
    ⟨p2,p47,p83,p359,p3656101,True.intro⟩ (by decide +kernel)

theorem p10240439109107 : Nat.Prime 10240439109107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,269,1009,18864493])
    ⟨p2,p269,p1009,p18864493,True.intro⟩ (by decide +kernel)

theorem p10240439111191 : Nat.Prime 10240439111191 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,41,2775186751])
    ⟨p2,p3,p3,p5,p41,p2775186751,True.intro⟩ (by decide +kernel)

theorem p10240439128771 : Nat.Prime 10240439128771 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,97,17957,195971])
    ⟨p2,p3,p5,p97,p17957,p195971,True.intro⟩ (by decide +kernel)

theorem p10240439128831 : Nat.Prime 10240439128831 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,3,5,4214172481])
    ⟨p2,p3,p3,p3,p3,p3,p5,p4214172481,True.intro⟩ (by decide +kernel)

theorem p10240439150257 : Nat.Prime 10240439150257 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,7,47,113,179,32059])
    ⟨p2,p2,p2,p2,p3,p7,p47,p113,p179,p32059,True.intro⟩ (by decide +kernel)

theorem p10240439194889 : Nat.Prime 10240439194889 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,7,62869,2908667])
    ⟨p2,p2,p2,p7,p62869,p2908667,True.intro⟩ (by decide +kernel)

theorem p10240439194939 : Nat.Prime 10240439194939 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,36923,46224301])
    ⟨p2,p3,p36923,p46224301,True.intro⟩ (by decide +kernel)

theorem p10240439196371 : Nat.Prime 10240439196371 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,5,31,33033674827])
    ⟨p2,p5,p31,p33033674827,True.intro⟩ (by decide +kernel)

theorem p10240439196569 : Nat.Prime 10240439196569 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,7,313,83461883])
    ⟨p2,p2,p2,p7,p7,p313,p83461883,True.intro⟩ (by decide +kernel)

theorem p10240439197057 : Nat.Prime 10240439197057 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,2,3,26667810409])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p26667810409,True.intro⟩ (by decide +kernel)

theorem p10240439200661 : Nat.Prime 10240439200661 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,5,512021960033])
    ⟨p2,p2,p5,p512021960033,True.intro⟩ (by decide +kernel)

theorem p10240439204843 : Nat.Prime 10240439204843 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,11,66496358473])
    ⟨p2,p7,p11,p66496358473,True.intro⟩ (by decide +kernel)

theorem p10240439258689 : Nat.Prime 10240439258689 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,3,53335621139])
    ⟨p2,p2,p2,p2,p2,p2,p3,p53335621139,True.intro⟩ (by decide +kernel)

theorem p10240439270519 : Nat.Prime 10240439270519 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,19,211,6581,194071])
    ⟨p2,p19,p211,p6581,p194071,True.intro⟩ (by decide +kernel)

theorem p10240439292247 : Nat.Prime 10240439292247 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,41,571,72903331])
    ⟨p2,p3,p41,p571,p72903331,True.intro⟩ (by decide +kernel)

theorem p10240439317873 : Nat.Prime 10240439317873 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,29,12923,569267])
    ⟨p2,p2,p2,p2,p3,p29,p12923,p569267,True.intro⟩ (by decide +kernel)

theorem p10240439326951 : Nat.Prime 10240439326951 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,5,7,9752799359])
    ⟨p2,p3,p5,p5,p7,p9752799359,True.intro⟩ (by decide +kernel)

theorem p10240439371787 : Nat.Prime 10240439371787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,41,163,58935067])
    ⟨p2,p13,p41,p163,p58935067,True.intro⟩ (by decide +kernel)

theorem p10240439372083 : Nat.Prime 10240439372083 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,42683,13328803])
    ⟨p2,p3,p3,p42683,p13328803,True.intro⟩ (by decide +kernel)

theorem p10240439372117 : Nat.Prime 10240439372117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,6959,367884731])
    ⟨p2,p2,p6959,p367884731,True.intro⟩ (by decide +kernel)

theorem p10240439372167 : Nat.Prime 10240439372167 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,17,23,23,1777,106801])
    ⟨p2,p3,p17,p23,p23,p1777,p106801,True.intro⟩ (by decide +kernel)

theorem p10240439373319 : Nat.Prime 10240439373319 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,7,11,11,31,47,113,12239])
    ⟨p2,p3,p7,p11,p11,p31,p47,p113,p12239,True.intro⟩ (by decide +kernel)

theorem p10240439392891 : Nat.Prime 10240439392891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,5,7,1303,1386089])
    ⟨p2,p3,p3,p3,p3,p5,p7,p1303,p1386089,True.intro⟩ (by decide +kernel)

theorem p10240439426363 : Nat.Prime 10240439426363 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,17,17,1042177837])
    ⟨p2,p17,p17,p17,p1042177837,True.intro⟩ (by decide +kernel)

theorem p10240439426507 : Nat.Prime 10240439426507 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,29,176559300457])
    ⟨p2,p29,p176559300457,True.intro⟩ (by decide +kernel)

theorem p10240439426677 : Nat.Prime 10240439426677 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,23,31799,388933])
    ⟨p2,p2,p3,p3,p23,p31799,p388933,True.intro⟩ (by decide +kernel)

theorem p10240439427167 : Nat.Prime 10240439427167 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,393863054891])
    ⟨p2,p13,p393863054891,True.intro⟩ (by decide +kernel)

theorem p10240439427437 : Nat.Prime 10240439427437 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,21011,121846169])
    ⟨p2,p2,p21011,p121846169,True.intro⟩ (by decide +kernel)

theorem p10240439431351 : Nat.Prime 10240439431351 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,5,31,2202245039])
    ⟨p2,p3,p5,p5,p31,p2202245039,True.intro⟩ (by decide +kernel)

theorem p10240439433209 : Nat.Prime 10240439433209 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,23,113,3463,142223])
    ⟨p2,p2,p2,p23,p113,p3463,p142223,True.intro⟩ (by decide +kernel)

theorem p10240439452093 : Nat.Prime 10240439452093 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,284456651447])
    ⟨p2,p2,p3,p3,p284456651447,True.intro⟩ (by decide +kernel)

theorem p10240439454499 : Nat.Prime 10240439454499 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,641,12289,19697])
    ⟨p2,p3,p11,p641,p12289,p19697,True.intro⟩ (by decide +kernel)

theorem p10240439498893 : Nat.Prime 10240439498893 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,4027,23545787])
    ⟨p2,p2,p3,p3,p3,p4027,p23545787,True.intro⟩ (by decide +kernel)

theorem p10240439504333 : Nat.Prime 10240439504333 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,5209,25867273])
    ⟨p2,p2,p19,p5209,p25867273,True.intro⟩ (by decide +kernel)

theorem p10240439509397 : Nat.Prime 10240439509397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5231,9643,50753])
    ⟨p2,p2,p5231,p9643,p50753,True.intro⟩ (by decide +kernel)

theorem p10240439514059 : Nat.Prime 10240439514059 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,31,83,153075421])
    ⟨p2,p13,p31,p83,p153075421,True.intro⟩ (by decide +kernel)

theorem p10240439546693 : Nat.Prime 10240439546693 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,41,953,3313,19777])
    ⟨p2,p2,p41,p953,p3313,p19777,True.intro⟩ (by decide +kernel)

theorem p10240439566001 : Nat.Prime 10240439566001 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,5,5,7,17,43027057])
    ⟨p2,p2,p2,p2,p5,p5,p5,p7,p17,p43027057,True.intro⟩ (by decide +kernel)

theorem p10240439567009 : Nat.Prime 10240439567009 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,7,7,9091,718391])
    ⟨p2,p2,p2,p2,p2,p7,p7,p9091,p718391,True.intro⟩ (by decide +kernel)

theorem p10240439567153 : Nat.Prime 10240439567153 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,1291,495761017])
    ⟨p2,p2,p2,p2,p1291,p495761017,True.intro⟩ (by decide +kernel)

theorem p10240439568413 : Nat.Prime 10240439568413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,137,313,7589,7867])
    ⟨p2,p2,p137,p313,p7589,p7867,True.intro⟩ (by decide +kernel)

theorem p10240439568493 : Nat.Prime 10240439568493 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,121909994863])
    ⟨p2,p2,p3,p7,p121909994863,True.intro⟩ (by decide +kernel)

theorem p10240439568559 : Nat.Prime 10240439568559 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,269,7823,811039])
    ⟨p2,p3,p269,p7823,p811039,True.intro⟩ (by decide +kernel)

theorem p10240439569127 : Nat.Prime 10240439569127 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,109507,3596693])
    ⟨p2,p13,p109507,p3596693,True.intro⟩ (by decide +kernel)

theorem p10240439576447 : Nat.Prime 10240439576447 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,67,467,9497,17231])
    ⟨p2,p67,p467,p9497,p17231,True.intro⟩ (by decide +kernel)

theorem p10240439605159 : Nat.Prime 10240439605159 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,41,56821,104659])
    ⟨p2,p3,p7,p41,p56821,p104659,True.intro⟩ (by decide +kernel)

theorem p10240439710477 : Nat.Prime 10240439710477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853369975873])
    ⟨p2,p2,p3,p853369975873,True.intro⟩ (by decide +kernel)

theorem p10240439736367 : Nat.Prime 10240439736367 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,7,1297,2347,26699])
    ⟨p2,p3,p3,p7,p1297,p2347,p26699,True.intro⟩ (by decide +kernel)

theorem p10240439744239 : Nat.Prime 10240439744239 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,155158177943])
    ⟨p2,p3,p11,p155158177943,True.intro⟩ (by decide +kernel)

theorem p10240439744263 : Nat.Prime 10240439744263 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,13,17,17,7433,8731])
    ⟨p2,p3,p7,p13,p17,p17,p7433,p8731,True.intro⟩ (by decide +kernel)

theorem p10240439744407 : Nat.Prime 10240439744407 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,6997,243924533])
    ⟨p2,p3,p6997,p243924533,True.intro⟩ (by decide +kernel)

theorem p10240439747287 : Nat.Prime 10240439747287 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,193,853,1481027])
    ⟨p2,p3,p7,p193,p853,p1481027,True.intro⟩ (by decide +kernel)

theorem p10240439752159 : Nat.Prime 10240439752159 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,7,11,131,199,850261])
    ⟨p2,p3,p7,p11,p131,p199,p850261,True.intro⟩ (by decide +kernel)

theorem p10240439798549 : Nat.Prime 10240439798549 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,89,89,811,10771])
    ⟨p2,p2,p37,p89,p89,p811,p10771,True.intro⟩ (by decide +kernel)

theorem p10240439805313 : Nat.Prime 10240439805313 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,2,3,89,299638337])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p89,p299638337,True.intro⟩ (by decide +kernel)

theorem p10240439827213 : Nat.Prime 10240439827213 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,3,7,1505061703])
    ⟨p2,p2,p3,p3,p3,p3,p3,p7,p1505061703,True.intro⟩ (by decide +kernel)

theorem p10240439885783 : Nat.Prime 10240439885783 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,251,33857,602513])
    ⟨p2,p251,p33857,p602513,True.intro⟩ (by decide +kernel)

theorem p10240439886409 : Nat.Prime 10240439886409 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,223,1993,960053])
    ⟨p2,p2,p2,p3,p223,p1993,p960053,True.intro⟩ (by decide +kernel)

theorem p10240439886527 : Nat.Prime 10240439886527 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,101,137,197,1878367])
    ⟨p2,p101,p137,p197,p1878367,True.intro⟩ (by decide +kernel)

theorem p10240439940673 : Nat.Prime 10240439940673 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,193,276350387])
    ⟨p2,p2,p2,p2,p2,p2,p3,p193,p276350387,True.intro⟩ (by decide +kernel)

theorem p10240439940953 : Nat.Prime 10240439940953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,17,19,1061,287321])
    ⟨p2,p2,p2,p13,p17,p19,p1061,p287321,True.intro⟩ (by decide +kernel)

theorem p10240439943697 : Nat.Prime 10240439943697 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,132157,1614311])
    ⟨p2,p2,p2,p2,p3,p132157,p1614311,True.intro⟩ (by decide +kernel)

theorem p10240439953729 : Nat.Prime 10240439953729 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,3,53335624759])
    ⟨p2,p2,p2,p2,p2,p2,p3,p53335624759,True.intro⟩ (by decide +kernel)

theorem p10240439993099 : Nat.Prime 10240439993099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,151,4844105957])
    ⟨p2,p7,p151,p4844105957,True.intro⟩ (by decide +kernel)

theorem p10240440017719 : Nat.Prime 10240440017719 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,7393,230858921])
    ⟨p2,p3,p7393,p230858921,True.intro⟩ (by decide +kernel)

theorem p10240440021761 : Nat.Prime 10240440021761 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,5,13,29,89,238439])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p13,p29,p89,p238439,True.intro⟩ (by decide +kernel)

theorem p10240440023353 : Nat.Prime 10240440023353 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,11,22907,241907])
    ⟨p2,p2,p2,p3,p7,p11,p22907,p241907,True.intro⟩ (by decide +kernel)

theorem p10240440028157 : Nat.Prime 10240440028157 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,109,347,5206661])
    ⟨p2,p2,p13,p109,p347,p5206661,True.intro⟩ (by decide +kernel)

theorem p10240440028541 : Nat.Prime 10240440028541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,23,37,3719,161783])
    ⟨p2,p2,p5,p23,p37,p3719,p161783,True.intro⟩ (by decide +kernel)

theorem p10240440028547 : Nat.Prime 10240440028547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,13,29,1940212207])
    ⟨p2,p7,p13,p29,p1940212207,True.intro⟩ (by decide +kernel)

theorem p10240440028607 : Nat.Prime 10240440028607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,41,2389,52274347])
    ⟨p2,p41,p2389,p52274347,True.intro⟩ (by decide +kernel)

theorem p10240440028843 : Nat.Prime 10240440028843 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,17,71,12197,115933])
    ⟨p2,p3,p17,p71,p12197,p115933,True.intro⟩ (by decide +kernel)

theorem p10240440031097 : Nat.Prime 10240440031097 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,19993,5820469])
    ⟨p2,p2,p2,p11,p19993,p5820469,True.intro⟩ (by decide +kernel)

theorem p10240440046229 : Nat.Prime 10240440046229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,52247143093])
    ⟨p2,p2,p7,p7,p52247143093,True.intro⟩ (by decide +kernel)

theorem p10240440056801 : Nat.Prime 10240440056801 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,5,12800550071])
    ⟨p2,p2,p2,p2,p2,p5,p5,p12800550071,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

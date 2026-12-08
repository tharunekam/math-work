import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP003
import TripleFullP009
import TripleFullP053
import TripleFullP088
import TripleFullP005
import TripleFullP043
import TripleFullP134
import TripleFullP124
import TripleFullP020
import TripleFullP047
import TripleFullP116
import TripleFullP063
import TripleFullP087
import TripleFullP001
import TripleFullP140
import TripleFullP128
import TripleFullP114
import TripleFullP102
import TripleFullP018
import TripleFullP082
import TripleFullP022
import TripleFullP025
import TripleFullP026
import TripleFullP132
import TripleFullP129
import TripleFullP067
import TripleFullP122
import TripleFullP012
import TripleFullP103
import TripleFullP048
import TripleFullP070
import TripleFullP139
import TripleFullP117
import TripleFullP024
import TripleFullP099
import TripleFullP030
import TripleFullP045
import TripleFullP032
import TripleFullP019
import TripleFullP006
import TripleFullP050
import TripleFullP108
import TripleFullP021
import TripleFullP060
import TripleFullP041
import TripleFullP120
import TripleFullP142
import TripleFullP137
import TripleFullP101
import TripleFullP071
import TripleFullP004
import TripleFullP095
import TripleFullP040
import TripleFullP016
import TripleFullP055
import TripleFullP090
import TripleFullP110
import TripleFullP115
import TripleFullP038
import TripleFullP118
import TripleFullP039
import TripleFullP100
import TripleFullP138
import TripleFullP079
import TripleFullP083
import TripleFullP109
import TripleFullP135
import TripleFullP123
import TripleFullP062
import TripleFullP068
import TripleFullP084
import TripleFullP028
import TripleFullP098
import TripleFullP136
import TripleFullP127
import TripleFullP015
import TripleFullP013
import TripleFullP105
import TripleFullP065

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240319725379 : Nat.Prime 10240319725379 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,233,1451,2003,7561])
    ⟨p2,p233,p1451,p2003,p7561,True.intro⟩ (by decide +kernel)

theorem p10240319725397 : Nat.Prime 10240319725397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,248587,10298527])
    ⟨p2,p2,p248587,p10298527,True.intro⟩ (by decide +kernel)

theorem p10240319725481 : Nat.Prime 10240319725481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,13,43,3923,116741])
    ⟨p2,p2,p2,p5,p13,p43,p3923,p116741,True.intro⟩ (by decide +kernel)

theorem p10240319725543 : Nat.Prime 10240319725543 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,189635550473])
    ⟨p2,p3,p3,p3,p189635550473,True.intro⟩ (by decide +kernel)

theorem p10240319725777 : Nat.Prime 10240319725777 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,7,10159047347])
    ⟨p2,p2,p2,p2,p3,p3,p7,p10159047347,True.intro⟩ (by decide +kernel)

theorem p10240319727133 : Nat.Prime 10240319727133 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,11,23,20753,162529])
    ⟨p2,p2,p3,p11,p23,p20753,p162529,True.intro⟩ (by decide +kernel)

theorem p10240319729729 : Nat.Prime 10240319729729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,11,11,1322355337])
    ⟨p2,p2,p2,p2,p2,p2,p11,p11,p1322355337,True.intro⟩ (by decide +kernel)

theorem p10240319745959 : Nat.Prime 10240319745959 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,594179,8617201])
    ⟨p2,p594179,p8617201,True.intro⟩ (by decide +kernel)

theorem p10240319771849 : Nat.Prime 10240319771849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1093,1171125317])
    ⟨p2,p2,p2,p1093,p1171125317,True.intro⟩ (by decide +kernel)

theorem p10240319771933 : Nat.Prime 10240319771933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560079942983])
    ⟨p2,p2,p2560079942983,True.intro⟩ (by decide +kernel)

theorem p10240319779601 : Nat.Prime 10240319779601 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,5,25600799449])
    ⟨p2,p2,p2,p2,p5,p5,p25600799449,True.intro⟩ (by decide +kernel)

theorem p10240319870203 : Nat.Prime 10240319870203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,2039,837037753])
    ⟨p2,p3,p2039,p837037753,True.intro⟩ (by decide +kernel)

theorem p10240319976251 : Nat.Prime 10240319976251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,5,5,7,13,90024791])
    ⟨p2,p5,p5,p5,p5,p7,p13,p90024791,True.intro⟩ (by decide +kernel)

theorem p10240320064087 : Nat.Prime 10240320064087 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,17881,4545181])
    ⟨p2,p3,p3,p7,p17881,p4545181,True.intro⟩ (by decide +kernel)

theorem p10240320097967 : Nat.Prime 10240320097967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,31,31,25169,30241])
    ⟨p2,p7,p31,p31,p25169,p30241,True.intro⟩ (by decide +kernel)

theorem p10240320115301 : Nat.Prime 10240320115301 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,11,9309381923])
    ⟨p2,p2,p5,p5,p11,p9309381923,True.intro⟩ (by decide +kernel)

theorem p10240320239689 : Nat.Prime 10240320239689 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,7,11,461,491,24481])
    ⟨p2,p2,p2,p3,p7,p11,p461,p491,p24481,True.intro⟩ (by decide +kernel)

theorem p10240320327613 : Nat.Prime 10240320327613 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,883,30091,32117])
    ⟨p2,p2,p3,p883,p30091,p32117,True.intro⟩ (by decide +kernel)

theorem p10240320531953 : Nat.Prime 10240320531953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,91431433321])
    ⟨p2,p2,p2,p2,p7,p91431433321,True.intro⟩ (by decide +kernel)

theorem p10240320557039 : Nat.Prime 10240320557039 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,11,13,35805316633])
    ⟨p2,p11,p13,p35805316633,True.intro⟩ (by decide +kernel)

theorem p10240320557209 : Nat.Prime 10240320557209 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,7,113,643,838909])
    ⟨p2,p2,p2,p3,p7,p113,p643,p838909,True.intro⟩ (by decide +kernel)

theorem p10240320557521 : Nat.Prime 10240320557521 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,3,5,4740889147])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p4740889147,True.intro⟩ (by decide +kernel)

theorem p10240320557591 : Nat.Prime 10240320557591 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,10597,96634147])
    ⟨p2,p5,p10597,p96634147,True.intro⟩ (by decide +kernel)

theorem p10240320565451 : Nat.Prime 10240320565451 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,181919,1125811])
    ⟨p2,p5,p5,p181919,p1125811,True.intro⟩ (by decide +kernel)

theorem p10240320682003 : Nat.Prime 10240320682003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706720113667])
    ⟨p2,p3,p1706720113667,True.intro⟩ (by decide +kernel)

theorem p10240320692957 : Nat.Prime 10240320692957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,103,1462067489])
    ⟨p2,p2,p17,p103,p1462067489,True.intro⟩ (by decide +kernel)

theorem p10240320699659 : Nat.Prime 10240320699659 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,101,127,1931,29531])
    ⟨p2,p7,p101,p127,p1931,p29531,True.intro⟩ (by decide +kernel)

theorem p10240320699853 : Nat.Prime 10240320699853 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,71,257,46767143])
    ⟨p2,p2,p3,p71,p257,p46767143,True.intro⟩ (by decide +kernel)

theorem p10240320700091 : Nat.Prime 10240320700091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,13,13,43117,140533])
    ⟨p2,p5,p13,p13,p43117,p140533,True.intro⟩ (by decide +kernel)

theorem p10240320700319 : Nat.Prime 10240320700319 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,547,9360439397])
    ⟨p2,p547,p9360439397,True.intro⟩ (by decide +kernel)

theorem p10240320702277 : Nat.Prime 10240320702277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,7,49697,817679])
    ⟨p2,p2,p3,p3,p7,p49697,p817679,True.intro⟩ (by decide +kernel)

theorem p10240320712529 : Nat.Prime 10240320712529 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,97,263,1291,19433])
    ⟨p2,p2,p2,p2,p97,p263,p1291,p19433,True.intro⟩ (by decide +kernel)

theorem p10240320717841 : Nat.Prime 10240320717841 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,5,821,4969,10459])
    ⟨p2,p2,p2,p2,p3,p5,p821,p4969,p10459,True.intro⟩ (by decide +kernel)

theorem p10240320736123 : Nat.Prime 10240320736123 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,201667,8463061])
    ⟨p2,p3,p201667,p8463061,True.intro⟩ (by decide +kernel)

theorem p10240320823963 : Nat.Prime 10240320823963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706720137327])
    ⟨p2,p3,p1706720137327,True.intro⟩ (by decide +kernel)

theorem p10240320829027 : Nat.Prime 10240320829027 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,59,109,265389541])
    ⟨p2,p3,p59,p109,p265389541,True.intro⟩ (by decide +kernel)

theorem p10240320841763 : Nat.Prime 10240320841763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,47,21803,454231])
    ⟨p2,p11,p47,p21803,p454231,True.intro⟩ (by decide +kernel)

theorem p10240320896131 : Nat.Prime 10240320896131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,13,13,13,23,67,100823])
    ⟨p2,p3,p5,p13,p13,p13,p23,p67,p100823,True.intro⟩ (by decide +kernel)

theorem p10240320896137 : Nat.Prime 10240320896137 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,41,3468943393])
    ⟨p2,p2,p2,p3,p3,p41,p3468943393,True.intro⟩ (by decide +kernel)

theorem p10240320950417 : Nat.Prime 10240320950417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,139,4079,1128821])
    ⟨p2,p2,p2,p2,p139,p4079,p1128821,True.intro⟩ (by decide +kernel)

theorem p10240320963227 : Nat.Prime 10240320963227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120160481613])
    ⟨p2,p5120160481613,True.intro⟩ (by decide +kernel)

theorem p10240321014509 : Nat.Prime 10240321014509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,196929250279])
    ⟨p2,p2,p13,p196929250279,True.intro⟩ (by decide +kernel)

theorem p10240321014941 : Nat.Prime 10240321014941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512016050747])
    ⟨p2,p2,p5,p512016050747,True.intro⟩ (by decide +kernel)

theorem p10240321070831 : Nat.Prime 10240321070831 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,53,269,71826619])
    ⟨p2,p5,p53,p269,p71826619,True.intro⟩ (by decide +kernel)

theorem p10240321071751 : Nat.Prime 10240321071751 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,5,5,7,11,17,71,107,1373])
    ⟨p2,p3,p5,p5,p5,p7,p11,p17,p71,p107,p1373,True.intro⟩ (by decide +kernel)

theorem p10240321071823 : Nat.Prime 10240321071823 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,29,3097495787])
    ⟨p2,p3,p19,p29,p3097495787,True.intro⟩ (by decide +kernel)

theorem p10240321074839 : Nat.Prime 10240321074839 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,29,31,4787,1189763])
    ⟨p2,p29,p31,p4787,p1189763,True.intro⟩ (by decide +kernel)

theorem p10240321088369 : Nat.Prime 10240321088369 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,3203,28545563])
    ⟨p2,p2,p2,p2,p7,p3203,p28545563,True.intro⟩ (by decide +kernel)

theorem p10240321268231 : Nat.Prime 10240321268231 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,20117,50903819])
    ⟨p2,p5,p20117,p50903819,True.intro⟩ (by decide +kernel)

theorem p10240321301783 : Nat.Prime 10240321301783 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,13,397,90189721])
    ⟨p2,p11,p13,p397,p90189721,True.intro⟩ (by decide +kernel)

theorem p10240321584887 : Nat.Prime 10240321584887 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,43,461,2861,90281])
    ⟨p2,p43,p461,p2861,p90281,True.intro⟩ (by decide +kernel)

theorem p10240321619597 : Nat.Prime 10240321619597 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,67,38210155297])
    ⟨p2,p2,p67,p38210155297,True.intro⟩ (by decide +kernel)

theorem p10240321664093 : Nat.Prime 10240321664093 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,43,15031,304687])
    ⟨p2,p2,p13,p43,p15031,p304687,True.intro⟩ (by decide +kernel)

theorem p10240321673863 : Nat.Prime 10240321673863 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,7,29,73,12796787])
    ⟨p2,p3,p3,p3,p7,p29,p73,p12796787,True.intro⟩ (by decide +kernel)

theorem p10240321870237 : Nat.Prime 10240321870237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,31,131,2221,94613])
    ⟨p2,p2,p3,p31,p131,p2221,p94613,True.intro⟩ (by decide +kernel)

theorem p10240321900829 : Nat.Prime 10240321900829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560080475207])
    ⟨p2,p2,p2560080475207,True.intro⟩ (by decide +kernel)

theorem p10240321903481 : Nat.Prime 10240321903481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,613,417631399])
    ⟨p2,p2,p2,p5,p613,p417631399,True.intro⟩ (by decide +kernel)

theorem p10240321922993 : Nat.Prime 10240321922993 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,91431445741])
    ⟨p2,p2,p2,p2,p7,p91431445741,True.intro⟩ (by decide +kernel)

theorem p10240321988669 : Nat.Prime 10240321988669 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2557,1001204731])
    ⟨p2,p2,p2557,p1001204731,True.intro⟩ (by decide +kernel)

theorem p10240322044891 : Nat.Prime 10240322044891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,31,19843,79273])
    ⟨p2,p3,p5,p7,p31,p19843,p79273,True.intro⟩ (by decide +kernel)

theorem p10240322045711 : Nat.Prime 10240322045711 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,5,487,2102735533])
    ⟨p2,p5,p487,p2102735533,True.intro⟩ (by decide +kernel)

theorem p10240322045999 : Nat.Prime 10240322045999 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,11,17659,26358751])
    ⟨p2,p11,p17659,p26358751,True.intro⟩ (by decide +kernel)

theorem p10240322100263 : Nat.Prime 10240322100263 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,86201,59397931])
    ⟨p2,p86201,p59397931,True.intro⟩ (by decide +kernel)

theorem p10240322187671 : Nat.Prime 10240322187671 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,1024032218767])
    ⟨p2,p5,p1024032218767,True.intro⟩ (by decide +kernel)

theorem p10240322269189 : Nat.Prime 10240322269189 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,11,43,43,2003,20947])
    ⟨p2,p2,p3,p11,p43,p43,p2003,p20947,True.intro⟩ (by decide +kernel)

theorem p10240322275721 : Nat.Prime 10240322275721 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,5,81371,3146183])
    ⟨p2,p2,p2,p5,p81371,p3146183,True.intro⟩ (by decide +kernel)

theorem p10240322275723 : Nat.Prime 10240322275723 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,11,4229,5241239])
    ⟨p2,p3,p7,p11,p4229,p5241239,True.intro⟩ (by decide +kernel)

theorem p10240322275949 : Nat.Prime 10240322275949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7541,339488207])
    ⟨p2,p2,p7541,p339488207,True.intro⟩ (by decide +kernel)

theorem p10240322275961 : Nat.Prime 10240322275961 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,29,1261123433])
    ⟨p2,p2,p2,p5,p7,p29,p1261123433,True.intro⟩ (by decide +kernel)

theorem p10240322276563 : Nat.Prime 10240322276563 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,243817197061])
    ⟨p2,p3,p7,p243817197061,True.intro⟩ (by decide +kernel)

theorem p10240322276941 : Nat.Prime 10240322276941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,7,24381719707])
    ⟨p2,p2,p3,p5,p7,p24381719707,True.intro⟩ (by decide +kernel)

theorem p10240322418019 : Nat.Prime 10240322418019 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,11,7388400013])
    ⟨p2,p3,p3,p7,p11,p7388400013,True.intro⟩ (by decide +kernel)

theorem p10240322472283 : Nat.Prime 10240322472283 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,440543,553447])
    ⟨p2,p3,p7,p440543,p553447,True.intro⟩ (by decide +kernel)

theorem p10240322485187 : Nat.Prime 10240322485187 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120161242593])
    ⟨p2,p5120161242593,True.intro⟩ (by decide +kernel)

theorem p10240322764619 : Nat.Prime 10240322764619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,906371,5649079])
    ⟨p2,p906371,p5649079,True.intro⟩ (by decide +kernel)

theorem p10240322857291 : Nat.Prime 10240322857291 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,5,19,137,2543,17189])
    ⟨p2,p3,p3,p5,p19,p137,p2543,p17189,True.intro⟩ (by decide +kernel)

theorem p10240322875007 : Nat.Prime 10240322875007 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,131,431,12954989])
    ⟨p2,p7,p131,p431,p12954989,True.intro⟩ (by decide +kernel)

theorem p10240322877607 : Nat.Prime 10240322877607 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,38287,44577023])
    ⟨p2,p3,p38287,p44577023,True.intro⟩ (by decide +kernel)

theorem p10240322878007 : Nat.Prime 10240322878007 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,393858572231])
    ⟨p2,p13,p393858572231,True.intro⟩ (by decide +kernel)

theorem p10240322880607 : Nat.Prime 10240322880607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,13,18755170111])
    ⟨p2,p3,p7,p13,p18755170111,True.intro⟩ (by decide +kernel)

theorem p10240322896721 : Nat.Prime 10240322896721 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,7,443,521,79229])
    ⟨p2,p2,p2,p2,p5,p7,p443,p521,p79229,True.intro⟩ (by decide +kernel)

theorem p10240322952883 : Nat.Prime 10240322952883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,23,6745930799])
    ⟨p2,p3,p11,p23,p6745930799,True.intro⟩ (by decide +kernel)

theorem p10240322954203 : Nat.Prime 10240322954203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,11,281,61350893])
    ⟨p2,p3,p3,p3,p11,p281,p61350893,True.intro⟩ (by decide +kernel)

theorem p10240323019711 : Nat.Prime 10240323019711 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,43,179,487,13009])
    ⟨p2,p3,p5,p7,p43,p179,p487,p13009,True.intro⟩ (by decide +kernel)

theorem p10240323020143 : Nat.Prime 10240323020143 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11831,144258347])
    ⟨p2,p3,p11831,p144258347,True.intro⟩ (by decide +kernel)

theorem p10240323040943 : Nat.Prime 10240323040943 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120161520471])
    ⟨p2,p5120161520471,True.intro⟩ (by decide +kernel)

theorem p10240323074273 : Nat.Prime 10240323074273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,29,15233,724403])
    ⟨p2,p2,p2,p2,p2,p29,p15233,p724403,True.intro⟩ (by decide +kernel)

theorem p10240323107939 : Nat.Prime 10240323107939 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,19,53,66033371])
    ⟨p2,p7,p11,p19,p53,p66033371,True.intro⟩ (by decide +kernel)

theorem p10240323108083 : Nat.Prime 10240323108083 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,21163,241939307])
    ⟨p2,p21163,p241939307,True.intro⟩ (by decide +kernel)

theorem p10240323108227 : Nat.Prime 10240323108227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,151,6829,4965347])
    ⟨p2,p151,p6829,p4965347,True.intro⟩ (by decide +kernel)

theorem p10240323108371 : Nat.Prime 10240323108371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1217,9739,86399])
    ⟨p2,p5,p1217,p9739,p86399,True.intro⟩ (by decide +kernel)

theorem p10240323128729 : Nat.Prime 10240323128729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,11,59,281761037])
    ⟨p2,p2,p2,p7,p11,p59,p281761037,True.intro⟩ (by decide +kernel)

theorem p10240323224491 : Nat.Prime 10240323224491 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,3,5,103,1104673487])
    ⟨p2,p3,p3,p5,p103,p1104673487,True.intro⟩ (by decide +kernel)

theorem p10240323250043 : Nat.Prime 10240323250043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,47,4736504741])
    ⟨p2,p23,p47,p4736504741,True.intro⟩ (by decide +kernel)

theorem p10240323250093 : Nat.Prime 10240323250093 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,13,643,102088799])
    ⟨p2,p2,p3,p13,p643,p102088799,True.intro⟩ (by decide +kernel)

theorem p10240323250117 : Nat.Prime 10240323250117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853360270843])
    ⟨p2,p2,p3,p853360270843,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

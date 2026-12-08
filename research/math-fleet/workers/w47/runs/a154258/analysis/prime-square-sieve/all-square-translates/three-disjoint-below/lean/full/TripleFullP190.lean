import AllSquareTriples
import TripleFullP000
import TripleFullP105
import TripleFullP004
import TripleFullP088
import TripleFullP134
import TripleFullP098
import TripleFullP042
import TripleFullP099
import TripleFullP120
import TripleFullP082
import TripleFullP019
import TripleFullP040
import TripleFullP001
import TripleFullP059
import TripleFullP007
import TripleFullP008
import TripleFullP005
import TripleFullP017
import TripleFullP089
import TripleFullP097
import TripleFullP015
import TripleFullP022
import TripleFullP010
import TripleFullP061
import TripleFullP072
import TripleFullP075
import TripleFullP138
import TripleFullP026
import TripleFullP102
import TripleFullP129
import TripleFullP125
import TripleFullP137
import TripleFullP100
import TripleFullP012
import TripleFullP067
import TripleFullP139
import TripleFullP030
import TripleFullP049
import TripleFullP086
import TripleFullP085
import TripleFullP003
import TripleFullP006
import TripleFullP025
import TripleFullP132
import TripleFullP029
import TripleFullP079
import TripleFullP140
import TripleFullP009
import TripleFullP028
import TripleFullP018
import TripleFullP130
import TripleFullP048
import TripleFullP064
import TripleFullP057
import TripleFullP117
import TripleFullP037
import TripleFullP020
import TripleFullP002
import TripleFullP106
import TripleFullP069
import TripleFullP083
import TripleFullP114
import TripleFullP128
import TripleFullP011
import TripleFullP108
import TripleFullP062
import TripleFullP122
import TripleFullP124
import TripleFullP027
import TripleFullP123
import TripleFullP096
import TripleFullP036
import TripleFullP046
import TripleFullP056
import TripleFullP142
import TripleFullP068
import TripleFullP094
import TripleFullP051
import TripleFullP131
import TripleFullP111
import TripleFullP091
import TripleFullP092
import TripleFullP126
import TripleFullP034
import TripleFullP093
import TripleFullP081
import TripleFullP045

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240326298903 : Nat.Prime 10240326298903 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,7,7,37,134482787])
    ⟨p2,p3,p7,p7,p7,p37,p134482787,True.intro⟩ (by decide +kernel)

theorem p10240326298919 : Nat.Prime 10240326298919 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,173,2837,10432259])
    ⟨p2,p173,p2837,p10432259,True.intro⟩ (by decide +kernel)

theorem p10240326302147 : Nat.Prime 10240326302147 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,29,176557350037])
    ⟨p2,p29,p176557350037,True.intro⟩ (by decide +kernel)

theorem p10240326303121 : Nat.Prime 10240326303121 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,3,3,5,37,42710737])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p5,p37,p42710737,True.intro⟩ (by decide +kernel)

theorem p10240326305579 : Nat.Prime 10240326305579 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,107923,47442743])
    ⟨p2,p107923,p47442743,True.intro⟩ (by decide +kernel)

theorem p10240326306239 : Nat.Prime 10240326306239 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,199,3675637583])
    ⟨p2,p7,p199,p3675637583,True.intro⟩ (by decide +kernel)

theorem p10240326306697 : Nat.Prime 10240326306697 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,17,23,233,4683493])
    ⟨p2,p2,p2,p3,p17,p23,p233,p4683493,True.intro⟩ (by decide +kernel)

theorem p10240326306841 : Nat.Prime 10240326306841 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,3,5,7,7,18869,92297])
    ⟨p2,p2,p2,p3,p5,p7,p7,p18869,p92297,True.intro⟩ (by decide +kernel)

theorem p10240326307009 : Nat.Prime 10240326307009 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,3,3,3,3,7,677,416833])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p7,p677,p416833,True.intro⟩ (by decide +kernel)

theorem p10240326307273 : Nat.Prime 10240326307273 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,19,613,5827,6287])
    ⟨p2,p2,p2,p3,p19,p613,p5827,p6287,True.intro⟩ (by decide +kernel)

theorem p10240326309449 : Nat.Prime 10240326309449 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,41,509,3779,16231])
    ⟨p2,p2,p2,p41,p509,p3779,p16231,True.intro⟩ (by decide +kernel)

theorem p10240326312721 : Nat.Prime 10240326312721 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,5,7,7,73,11928439])
    ⟨p2,p2,p2,p2,p3,p5,p7,p7,p73,p11928439,True.intro⟩ (by decide +kernel)

theorem p10240326313829 : Nat.Prime 10240326313829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,5279,37304291])
    ⟨p2,p2,p13,p5279,p37304291,True.intro⟩ (by decide +kernel)

theorem p10240326314389 : Nat.Prime 10240326314389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,839,13931,24337])
    ⟨p2,p2,p3,p3,p839,p13931,p24337,True.intro⟩ (by decide +kernel)

theorem p10240326314651 : Nat.Prime 10240326314651 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,53,8011,482371])
    ⟨p2,p5,p5,p53,p8011,p482371,True.intro⟩ (by decide +kernel)

theorem p10240326314693 : Nat.Prime 10240326314693 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1433833,1785481])
    ⟨p2,p2,p1433833,p1785481,True.intro⟩ (by decide +kernel)

theorem p10240326314773 : Nat.Prime 10240326314773 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,853360526231])
    ⟨p2,p2,p3,p853360526231,True.intro⟩ (by decide +kernel)

theorem p10240326314989 : Nat.Prime 10240326314989 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,3,7,11,349,967,32839])
    ⟨p2,p2,p3,p7,p11,p349,p967,p32839,True.intro⟩ (by decide +kernel)

theorem p10240326315083 : Nat.Prime 10240326315083 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,59,1129,76866631])
    ⟨p2,p59,p1129,p76866631,True.intro⟩ (by decide +kernel)

theorem p10240326315371 : Nat.Prime 10240326315371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,29,35311470053])
    ⟨p2,p5,p29,p35311470053,True.intro⟩ (by decide +kernel)

theorem p10240326317311 : Nat.Prime 10240326317311 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,31,11011103567])
    ⟨p2,p3,p5,p31,p11011103567,True.intro⟩ (by decide +kernel)

theorem p10240326318941 : Nat.Prime 10240326318941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512016315947])
    ⟨p2,p2,p5,p512016315947,True.intro⟩ (by decide +kernel)

theorem p10240326319669 : Nat.Prime 10240326319669 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,23,607,61124599])
    ⟨p2,p2,p3,p23,p607,p61124599,True.intro⟩ (by decide +kernel)

theorem p10240326322769 : Nat.Prime 10240326322769 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,71,10529,856147])
    ⟨p2,p2,p2,p2,p71,p10529,p856147,True.intro⟩ (by decide +kernel)

theorem p10240326325673 : Nat.Prime 10240326325673 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280040790709])
    ⟨p2,p2,p2,p1280040790709,True.intro⟩ (by decide +kernel)

theorem p10240326326623 : Nat.Prime 10240326326623 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,29,45427,185077])
    ⟨p2,p3,p7,p29,p45427,p185077,True.intro⟩ (by decide +kernel)

theorem p10240326327139 : Nat.Prime 10240326327139 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,1706721054523])
    ⟨p2,p3,p1706721054523,True.intro⟩ (by decide +kernel)

theorem p10240326327641 : Nat.Prime 10240326327641 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,17,19,109,7271513])
    ⟨p2,p2,p2,p5,p17,p19,p109,p7271513,True.intro⟩ (by decide +kernel)

theorem p10240326327937 : Nat.Prime 10240326327937 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,2,3,3851,6924829])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3851,p6924829,True.intro⟩ (by decide +kernel)

theorem p10240326328291 : Nat.Prime 10240326328291 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,2473,4523,30517])
    ⟨p2,p3,p5,p2473,p4523,p30517,True.intro⟩ (by decide +kernel)

theorem p10240326328901 : Nat.Prime 10240326328901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,102403263289])
    ⟨p2,p2,p5,p5,p102403263289,True.intro⟩ (by decide +kernel)

theorem p10240326330163 : Nat.Prime 10240326330163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706721055027])
    ⟨p2,p3,p1706721055027,True.intro⟩ (by decide +kernel)

theorem p10240326330613 : Nat.Prime 10240326330613 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,40973,2975341])
    ⟨p2,p2,p3,p7,p40973,p2975341,True.intro⟩ (by decide +kernel)

theorem p10240326332189 : Nat.Prime 10240326332189 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560081583047])
    ⟨p2,p2,p2560081583047,True.intro⟩ (by decide +kernel)

theorem p10240326332471 : Nat.Prime 10240326332471 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,13,269,7451,39301])
    ⟨p2,p5,p13,p269,p7451,p39301,True.intro⟩ (by decide +kernel)

theorem p10240326332477 : Nat.Prime 10240326332477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,18311,139811129])
    ⟨p2,p2,p18311,p139811129,True.intro⟩ (by decide +kernel)

theorem p10240326332909 : Nat.Prime 10240326332909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,52246562923])
    ⟨p2,p2,p7,p7,p52246562923,True.intro⟩ (by decide +kernel)

theorem p10240326334501 : Nat.Prime 10240326334501 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,5,5,157,977,44507])
    ⟨p2,p2,p3,p5,p5,p5,p157,p977,p44507,True.intro⟩ (by decide +kernel)

theorem p10240326335077 : Nat.Prime 10240326335077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853360527923])
    ⟨p2,p2,p3,p853360527923,True.intro⟩ (by decide +kernel)

theorem p10240326335329 : Nat.Prime 10240326335329 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,169843,628051])
    ⟨p2,p2,p2,p2,p2,p3,p169843,p628051,True.intro⟩ (by decide +kernel)

theorem p10240326335441 : Nat.Prime 10240326335441 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,43,2976839051])
    ⟨p2,p2,p2,p2,p5,p43,p2976839051,True.intro⟩ (by decide +kernel)

theorem p10240326335509 : Nat.Prime 10240326335509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,107,23567,338411])
    ⟨p2,p2,p3,p107,p23567,p338411,True.intro⟩ (by decide +kernel)

theorem p10240326335543 : Nat.Prime 10240326335543 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,61,61,3907,352193])
    ⟨p2,p61,p61,p3907,p352193,True.intro⟩ (by decide +kernel)

theorem p10240326335917 : Nat.Prime 10240326335917 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,509,673,830383])
    ⟨p2,p2,p3,p3,p509,p673,p830383,True.intro⟩ (by decide +kernel)

theorem p10240326336509 : Nat.Prime 10240326336509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,41,41,1522951567])
    ⟨p2,p2,p41,p41,p1522951567,True.intro⟩ (by decide +kernel)

theorem p10240326337093 : Nat.Prime 10240326337093 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,17,76039,660157])
    ⟨p2,p2,p3,p17,p76039,p660157,True.intro⟩ (by decide +kernel)

theorem p10240326337391 : Nat.Prime 10240326337391 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,20063,51040853])
    ⟨p2,p5,p20063,p51040853,True.intro⟩ (by decide +kernel)

theorem p10240326337543 : Nat.Prime 10240326337543 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,1531,159253621])
    ⟨p2,p3,p7,p1531,p159253621,True.intro⟩ (by decide +kernel)

theorem p10240326337841 : Nat.Prime 10240326337841 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,5,17,7759,970441])
    ⟨p2,p2,p2,p2,p5,p17,p7759,p970441,True.intro⟩ (by decide +kernel)

theorem p10240326338509 : Nat.Prime 10240326338509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,7,19,449,4763359])
    ⟨p2,p2,p3,p3,p7,p19,p449,p4763359,True.intro⟩ (by decide +kernel)

theorem p10240326344161 : Nat.Prime 10240326344161 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,2,3,3,3,5,11,1949,110567])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p11,p1949,p110567,True.intro⟩ (by decide +kernel)

theorem p10240326344593 : Nat.Prime 10240326344593 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,3,3,839,9417743])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p839,p9417743,True.intro⟩ (by decide +kernel)

theorem p10240326344627 : Nat.Prime 10240326344627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,19,41,938962621])
    ⟨p2,p7,p19,p41,p938962621,True.intro⟩ (by decide +kernel)

theorem p10240326345127 : Nat.Prime 10240326345127 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706721057521])
    ⟨p2,p3,p1706721057521,True.intro⟩ (by decide +kernel)

theorem p10240326346741 : Nat.Prime 10240326346741 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,7,24381729397])
    ⟨p2,p2,p3,p5,p7,p24381729397,True.intro⟩ (by decide +kernel)

theorem p10240326347737 : Nat.Prime 10240326347737 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,241,1770457529])
    ⟨p2,p2,p2,p3,p241,p1770457529,True.intro⟩ (by decide +kernel)

theorem p10240326348101 : Nat.Prime 10240326348101 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,1847,55443023])
    ⟨p2,p2,p5,p5,p1847,p55443023,True.intro⟩ (by decide +kernel)

theorem p10240326348229 : Nat.Prime 10240326348229 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,97,5869,499661])
    ⟨p2,p2,p3,p3,p97,p5869,p499661,True.intro⟩ (by decide +kernel)

theorem p10240326348269 : Nat.Prime 10240326348269 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,8737,293016091])
    ⟨p2,p2,p8737,p293016091,True.intro⟩ (by decide +kernel)

theorem p10240326348313 : Nat.Prime 10240326348313 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,17,19,2477,533303])
    ⟨p2,p2,p2,p3,p17,p19,p2477,p533303,True.intro⟩ (by decide +kernel)

theorem p10240326348319 : Nat.Prime 10240326348319 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,3,3,11,5746535549])
    ⟨p2,p3,p3,p3,p3,p11,p5746535549,True.intro⟩ (by decide +kernel)

theorem p10240326348337 : Nat.Prime 10240326348337 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,7,10159053917])
    ⟨p2,p2,p2,p2,p3,p3,p7,p10159053917,True.intro⟩ (by decide +kernel)

theorem p10240326348367 : Nat.Prime 10240326348367 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,35729,47768509])
    ⟨p2,p3,p35729,p47768509,True.intro⟩ (by decide +kernel)

theorem p10240326348457 : Nat.Prime 10240326348457 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,67,6368362157])
    ⟨p2,p2,p2,p3,p67,p6368362157,True.intro⟩ (by decide +kernel)

theorem p10240326348697 : Nat.Prime 10240326348697 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,3,617,997,77069])
    ⟨p2,p2,p2,p3,p3,p3,p617,p997,p77069,True.intro⟩ (by decide +kernel)

theorem p10240326348821 : Nat.Prime 10240326348821 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,17011,30099131])
    ⟨p2,p2,p5,p17011,p30099131,True.intro⟩ (by decide +kernel)

theorem p10240326349301 : Nat.Prime 10240326349301 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,19,29,41,4532923])
    ⟨p2,p2,p5,p5,p19,p29,p41,p4532923,True.intro⟩ (by decide +kernel)

theorem p10240326350057 : Nat.Prime 10240326350057 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,116367344887])
    ⟨p2,p2,p2,p11,p116367344887,True.intro⟩ (by decide +kernel)

theorem p10240326351319 : Nat.Prime 10240326351319 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,7,2267,5407,19891])
    ⟨p2,p3,p7,p2267,p5407,p19891,True.intro⟩ (by decide +kernel)

theorem p10240326351349 : Nat.Prime 10240326351349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,31,27527759009])
    ⟨p2,p2,p3,p31,p27527759009,True.intro⟩ (by decide +kernel)

theorem p10240326351413 : Nat.Prime 10240326351413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,127,1777,11343907])
    ⟨p2,p2,p127,p1777,p11343907,True.intro⟩ (by decide +kernel)

theorem p10240326352573 : Nat.Prime 10240326352573 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,72337,11797013])
    ⟨p2,p2,p3,p72337,p11797013,True.intro⟩ (by decide +kernel)

theorem p10240326352913 : Nat.Prime 10240326352913 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,1597,2693,148817])
    ⟨p2,p2,p2,p2,p1597,p2693,p148817,True.intro⟩ (by decide +kernel)

theorem p10240326354641 : Nat.Prime 10240326354641 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,320027,399979])
    ⟨p2,p2,p2,p2,p5,p320027,p399979,True.intro⟩ (by decide +kernel)

theorem p10240326356003 : Nat.Prime 10240326356003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120163178001])
    ⟨p2,p5120163178001,True.intro⟩ (by decide +kernel)

theorem p10240326356021 : Nat.Prime 10240326356021 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,552241,927161])
    ⟨p2,p2,p5,p552241,p927161,True.intro⟩ (by decide +kernel)

theorem p10240326356179 : Nat.Prime 10240326356179 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,19,37,47,51654643])
    ⟨p2,p3,p19,p37,p47,p51654643,True.intro⟩ (by decide +kernel)

theorem p10240326356201 : Nat.Prime 10240326356201 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,17,131,22991303])
    ⟨p2,p2,p2,p5,p5,p17,p131,p22991303,True.intro⟩ (by decide +kernel)

theorem p10240326356243 : Nat.Prime 10240326356243 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,223049,22955329])
    ⟨p2,p223049,p22955329,True.intro⟩ (by decide +kernel)

theorem p10240326356287 : Nat.Prime 10240326356287 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,13,2383,55092839])
    ⟨p2,p3,p13,p2383,p55092839,True.intro⟩ (by decide +kernel)

theorem p10240326356317 : Nat.Prime 10240326356317 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,121908647099])
    ⟨p2,p2,p3,p7,p121908647099,True.intro⟩ (by decide +kernel)

theorem p10240326356321 : Nat.Prime 10240326356321 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,64002039727])
    ⟨p2,p2,p2,p2,p2,p5,p64002039727,True.intro⟩ (by decide +kernel)

theorem p10240326356597 : Nat.Prime 10240326356597 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,19,43,447644971])
    ⟨p2,p2,p7,p19,p43,p447644971,True.intro⟩ (by decide +kernel)

theorem p10240326356699 : Nat.Prime 10240326356699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,79,193,14600629])
    ⟨p2,p23,p79,p193,p14600629,True.intro⟩ (by decide +kernel)

theorem p10240326356851 : Nat.Prime 10240326356851 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,5,5,433,17518307])
    ⟨p2,p3,p3,p3,p5,p5,p433,p17518307,True.intro⟩ (by decide +kernel)

theorem p10240326357829 : Nat.Prime 10240326357829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,41,2973381637])
    ⟨p2,p2,p3,p7,p41,p2973381637,True.intro⟩ (by decide +kernel)

theorem p10240326358081 : Nat.Prime 10240326358081 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,2,2,3,5,7,13,89,461,2857])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p7,p13,p89,p461,p2857,True.intro⟩ (by decide +kernel)

theorem p10240326358793 : Nat.Prime 10240326358793 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,89,14382480841])
    ⟨p2,p2,p2,p89,p14382480841,True.intro⟩ (by decide +kernel)

theorem p10240326358817 : Nat.Prime 10240326358817 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,313,16333,62597])
    ⟨p2,p2,p2,p2,p2,p313,p16333,p62597,True.intro⟩ (by decide +kernel)

theorem p10240326359257 : Nat.Prime 10240326359257 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,7,19,151,21245843])
    ⟨p2,p2,p2,p3,p7,p19,p151,p21245843,True.intro⟩ (by decide +kernel)

theorem p10240326360413 : Nat.Prime 10240326360413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560081590103])
    ⟨p2,p2,p2560081590103,True.intro⟩ (by decide +kernel)

theorem p10240326361121 : Nat.Prime 10240326361121 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,16267,3934471])
    ⟨p2,p2,p2,p2,p2,p5,p16267,p3934471,True.intro⟩ (by decide +kernel)

theorem p10240326361163 : Nat.Prime 10240326361163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,61,199,3083,136813])
    ⟨p2,p61,p199,p3083,p136813,True.intro⟩ (by decide +kernel)

theorem p10240326361273 : Nat.Prime 10240326361273 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,7,41,1486690819])
    ⟨p2,p2,p2,p3,p7,p41,p1486690819,True.intro⟩ (by decide +kernel)

theorem p10240326361841 : Nat.Prime 10240326361841 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,19,6737056817])
    ⟨p2,p2,p2,p2,p5,p19,p6737056817,True.intro⟩ (by decide +kernel)

theorem p10240326361843 : Nat.Prime 10240326361843 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,43,419,6761,14011])
    ⟨p2,p3,p43,p419,p6761,p14011,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

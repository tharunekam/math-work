import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP007
import TripleFullP064
import TripleFullP023
import TripleFullP040
import TripleFullP002
import TripleFullP076
import TripleFullP092
import TripleFullP034
import TripleFullP017
import TripleFullP020
import TripleFullP100
import TripleFullP061
import TripleFullP054
import TripleFullP006
import TripleFullP013
import TripleFullP074
import TripleFullP067
import TripleFullP048
import TripleFullP010
import TripleFullP008
import TripleFullP069
import TripleFullP075
import TripleFullP009
import TripleFullP019
import TripleFullP003
import TripleFullP022
import TripleFullP047
import TripleFullP046
import TripleFullP052
import TripleFullP025
import TripleFullP004
import TripleFullP050
import TripleFullP032
import TripleFullP043
import TripleFullP062
import TripleFullP093
import TripleFullP073
import TripleFullP011
import TripleFullP084
import TripleFullP021
import TripleFullP018
import TripleFullP028
import TripleFullP078
import TripleFullP005
import TripleFullP014
import TripleFullP066
import TripleFullP039
import TripleFullP082
import TripleFullP024
import TripleFullP037
import TripleFullP055
import TripleFullP027
import TripleFullP085
import TripleFullP081
import TripleFullP065
import TripleFullP089
import TripleFullP087

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p109240979 : Nat.Prime 109240979 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,7,11,11,59,1093])
    ⟨p2,p7,p11,p11,p59,p1093,True.intro⟩ (by decide +kernel)

theorem p109340921 : Nat.Prime 109340921 :=
  prime_packet (g:=6) (width:=28) (qs:=[2,2,2,5,13,37,5683])
    ⟨p2,p2,p2,p5,p13,p37,p5683,True.intro⟩ (by decide +kernel)

theorem p109574473 : Nat.Prime 109574473 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,2,2,3,7,652229])
    ⟨p2,p2,p2,p3,p7,p652229,True.intro⟩ (by decide +kernel)

theorem p109574851 : Nat.Prime 109574851 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,5,5,7,11,53,179])
    ⟨p2,p3,p5,p5,p7,p11,p53,p179,True.intro⟩ (by decide +kernel)

theorem p109778863 : Nat.Prime 109778863 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,23,29,27431])
    ⟨p2,p3,p23,p29,p27431,True.intro⟩ (by decide +kernel)

theorem p109838567 : Nat.Prime 109838567 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,613,89591])
    ⟨p2,p613,p89591,True.intro⟩ (by decide +kernel)

theorem p110085959 : Nat.Prime 110085959 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,23,23,67,1553])
    ⟨p2,p23,p23,p67,p1553,True.intro⟩ (by decide +kernel)

theorem p110499101 : Nat.Prime 110499101 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,5,5,41,26951])
    ⟨p2,p2,p5,p5,p41,p26951,True.intro⟩ (by decide +kernel)

theorem p110510299 : Nat.Prime 110510299 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,3,3,3,2046487])
    ⟨p2,p3,p3,p3,p2046487,True.intro⟩ (by decide +kernel)

theorem p110566721 : Nat.Prime 110566721 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,2,5,11,101,311])
    ⟨p2,p2,p2,p2,p2,p2,p5,p11,p101,p311,True.intro⟩ (by decide +kernel)

theorem p110688199 : Nat.Prime 110688199 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,18448033])
    ⟨p2,p3,p18448033,True.intro⟩ (by decide +kernel)

theorem p110942543 : Nat.Prime 110942543 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,953,58207])
    ⟨p2,p953,p58207,True.intro⟩ (by decide +kernel)

theorem p111296963 : Nat.Prime 111296963 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,7,37,37,5807])
    ⟨p2,p7,p37,p37,p5807,True.intro⟩ (by decide +kernel)

theorem p111361903 : Nat.Prime 111361903 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,3,1163,15959])
    ⟨p2,p3,p1163,p15959,True.intro⟩ (by decide +kernel)

theorem p111676571 : Nat.Prime 111676571 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,17,31,21191])
    ⟨p2,p5,p17,p31,p21191,True.intro⟩ (by decide +kernel)

theorem p112162487 : Nat.Prime 112162487 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,56081243])
    ⟨p2,p56081243,True.intro⟩ (by decide +kernel)

theorem p112436767 : Nat.Prime 112436767 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,3,13,480499])
    ⟨p2,p3,p3,p13,p480499,True.intro⟩ (by decide +kernel)

theorem p112512541 : Nat.Prime 112512541 :=
  prime_packet (g:=10) (width:=28) (qs:=[2,2,3,5,7,267887])
    ⟨p2,p2,p3,p5,p7,p267887,True.intro⟩ (by decide +kernel)

theorem p112529843 : Nat.Prime 112529843 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,4871,11551])
    ⟨p2,p4871,p11551,True.intro⟩ (by decide +kernel)

theorem p113104391 : Nat.Prime 113104391 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,5,7,1615777])
    ⟨p2,p5,p7,p1615777,True.intro⟩ (by decide +kernel)

theorem p113249111 : Nat.Prime 113249111 :=
  prime_packet (g:=31) (width:=28) (qs:=[2,5,13,871147])
    ⟨p2,p5,p13,p871147,True.intro⟩ (by decide +kernel)

theorem p113264113 : Nat.Prime 113264113 :=
  prime_packet (g:=15) (width:=28) (qs:=[2,2,2,2,3,13,181513])
    ⟨p2,p2,p2,p2,p3,p13,p181513,True.intro⟩ (by decide +kernel)

theorem p113329367 : Nat.Prime 113329367 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,31,211,8663])
    ⟨p2,p31,p211,p8663,True.intro⟩ (by decide +kernel)

theorem p113553283 : Nat.Prime 113553283 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,43,71,6199])
    ⟨p2,p3,p43,p71,p6199,True.intro⟩ (by decide +kernel)

theorem p113598791 : Nat.Prime 113598791 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,5,1451,7829])
    ⟨p2,p5,p1451,p7829,True.intro⟩ (by decide +kernel)

theorem p114141583 : Nat.Prime 114141583 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,3,3,2113733])
    ⟨p2,p3,p3,p3,p2113733,True.intro⟩ (by decide +kernel)

theorem p114145807 : Nat.Prime 114145807 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,19,1001279])
    ⟨p2,p3,p19,p1001279,True.intro⟩ (by decide +kernel)

theorem p114287581 : Nat.Prime 114287581 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,5,11,197,293])
    ⟨p2,p2,p3,p3,p5,p11,p197,p293,True.intro⟩ (by decide +kernel)

theorem p114642497 : Nat.Prime 114642497 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,2,1791289])
    ⟨p2,p2,p2,p2,p2,p2,p1791289,True.intro⟩ (by decide +kernel)

theorem p114666859 : Nat.Prime 114666859 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,3,827,7703])
    ⟨p2,p3,p3,p827,p7703,True.intro⟩ (by decide +kernel)

theorem p114885139 : Nat.Prime 114885139 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,23,673,1237])
    ⟨p2,p3,p23,p673,p1237,True.intro⟩ (by decide +kernel)

theorem p115012031 : Nat.Prime 115012031 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,5,7,89,18461])
    ⟨p2,p5,p7,p89,p18461,True.intro⟩ (by decide +kernel)

theorem p115043041 : Nat.Prime 115043041 :=
  prime_packet (g:=17) (width:=28) (qs:=[2,2,2,2,2,3,3,5,7,101,113])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p7,p101,p113,True.intro⟩ (by decide +kernel)

theorem p115133581 : Nat.Prime 115133581 :=
  prime_packet (g:=17) (width:=28) (qs:=[2,2,3,3,5,639631])
    ⟨p2,p2,p3,p3,p5,p639631,True.intro⟩ (by decide +kernel)

theorem p115156889 : Nat.Prime 115156889 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,7,11,71,2633])
    ⟨p2,p2,p2,p7,p11,p71,p2633,True.intro⟩ (by decide +kernel)

theorem p115226861 : Nat.Prime 115226861 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,5,7,29,101,281])
    ⟨p2,p2,p5,p7,p29,p101,p281,True.intro⟩ (by decide +kernel)

theorem p115443793 : Nat.Prime 115443793 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,2,2,2,3,3,3,3,281,317])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p281,p317,True.intro⟩ (by decide +kernel)

theorem p116194363 : Nat.Prime 116194363 :=
  prime_packet (g:=14) (width:=28) (qs:=[2,3,769,25183])
    ⟨p2,p3,p769,p25183,True.intro⟩ (by decide +kernel)

theorem p116205373 : Nat.Prime 116205373 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,151,21377])
    ⟨p2,p2,p3,p3,p151,p21377,True.intro⟩ (by decide +kernel)

theorem p116212667 : Nat.Prime 116212667 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,58106333])
    ⟨p2,p58106333,True.intro⟩ (by decide +kernel)

theorem p116244943 : Nat.Prime 116244943 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,11,11,160117])
    ⟨p2,p3,p11,p11,p160117,True.intro⟩ (by decide +kernel)

theorem p116318863 : Nat.Prime 116318863 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,3,3,11,17,11519])
    ⟨p2,p3,p3,p3,p11,p17,p11519,True.intro⟩ (by decide +kernel)

theorem p116414461 : Nat.Prime 116414461 :=
  prime_packet (g:=6) (width:=28) (qs:=[2,2,3,3,5,131,4937])
    ⟨p2,p2,p3,p3,p5,p131,p4937,True.intro⟩ (by decide +kernel)

theorem p116596547 : Nat.Prime 116596547 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,11,37,143239])
    ⟨p2,p11,p37,p143239,True.intro⟩ (by decide +kernel)

theorem p116775179 : Nat.Prime 116775179 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,13,19,236387])
    ⟨p2,p13,p19,p236387,True.intro⟩ (by decide +kernel)

theorem p117785249 : Nat.Prime 117785249 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,7,17,30931])
    ⟨p2,p2,p2,p2,p2,p7,p17,p30931,True.intro⟩ (by decide +kernel)

theorem p118645361 : Nat.Prime 118645361 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,5,79,18773])
    ⟨p2,p2,p2,p2,p5,p79,p18773,True.intro⟩ (by decide +kernel)

theorem p119224687 : Nat.Prime 119224687 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,3,7,23,83,1487])
    ⟨p2,p3,p7,p23,p83,p1487,True.intro⟩ (by decide +kernel)

theorem p120661217 : Nat.Prime 120661217 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,13,89,3259])
    ⟨p2,p2,p2,p2,p2,p13,p89,p3259,True.intro⟩ (by decide +kernel)

theorem p120839699 : Nat.Prime 120839699 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,7,521,16567])
    ⟨p2,p7,p521,p16567,True.intro⟩ (by decide +kernel)

theorem p121149419 : Nat.Prime 121149419 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,13,23,202591])
    ⟨p2,p13,p23,p202591,True.intro⟩ (by decide +kernel)

theorem p121540333 : Nat.Prime 121540333 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,197,51413])
    ⟨p2,p2,p3,p197,p51413,True.intro⟩ (by decide +kernel)

theorem p121767859 : Nat.Prime 121767859 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,3,59,114659])
    ⟨p2,p3,p3,p59,p114659,True.intro⟩ (by decide +kernel)

theorem p121846169 : Nat.Prime 121846169 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,29,525199])
    ⟨p2,p2,p2,p29,p525199,True.intro⟩ (by decide +kernel)

theorem p121907729 : Nat.Prime 121907729 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,23,337,983])
    ⟨p2,p2,p2,p2,p23,p337,p983,True.intro⟩ (by decide +kernel)

theorem p122035867 : Nat.Prime 122035867 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,20339311])
    ⟨p2,p3,p20339311,True.intro⟩ (by decide +kernel)

theorem p122468503 : Nat.Prime 122468503 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,13,673,2333])
    ⟨p2,p3,p13,p673,p2333,True.intro⟩ (by decide +kernel)

theorem p122537923 : Nat.Prime 122537923 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,13,1570999])
    ⟨p2,p3,p13,p1570999,True.intro⟩ (by decide +kernel)

theorem p122575603 : Nat.Prime 122575603 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,23,97,9157])
    ⟨p2,p3,p23,p97,p9157,True.intro⟩ (by decide +kernel)

theorem p122657723 : Nat.Prime 122657723 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,11,5575351])
    ⟨p2,p11,p5575351,True.intro⟩ (by decide +kernel)

theorem p123845129 : Nat.Prime 123845129 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,11,61,23071])
    ⟨p2,p2,p2,p11,p61,p23071,True.intro⟩ (by decide +kernel)

theorem p123944167 : Nat.Prime 123944167 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,3,1187,5801])
    ⟨p2,p3,p3,p1187,p5801,True.intro⟩ (by decide +kernel)

theorem p124217809 : Nat.Prime 124217809 :=
  prime_packet (g:=19) (width:=28) (qs:=[2,2,2,2,3,11,13,18097])
    ⟨p2,p2,p2,p2,p3,p11,p13,p18097,True.intro⟩ (by decide +kernel)

theorem p124269763 : Nat.Prime 124269763 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,17,31,39301])
    ⟨p2,p3,p17,p31,p39301,True.intro⟩ (by decide +kernel)

theorem p124728047 : Nat.Prime 124728047 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,19,109,30113])
    ⟨p2,p19,p109,p30113,True.intro⟩ (by decide +kernel)

theorem p125049779 : Nat.Prime 125049779 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,7,347,25741])
    ⟨p2,p7,p347,p25741,True.intro⟩ (by decide +kernel)

theorem p125283731 : Nat.Prime 125283731 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,11,13,79,1109])
    ⟨p2,p5,p11,p13,p79,p1109,True.intro⟩ (by decide +kernel)

theorem p125375759 : Nat.Prime 125375759 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,29,37,37,1579])
    ⟨p2,p29,p37,p37,p1579,True.intro⟩ (by decide +kernel)

theorem p125400851 : Nat.Prime 125400851 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,5,2508017])
    ⟨p2,p5,p5,p2508017,True.intro⟩ (by decide +kernel)

theorem p125453533 : Nat.Prime 125453533 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,37,43,6571])
    ⟨p2,p2,p3,p37,p43,p6571,True.intro⟩ (by decide +kernel)

theorem p125585107 : Nat.Prime 125585107 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,23,257,3541])
    ⟨p2,p3,p23,p257,p3541,True.intro⟩ (by decide +kernel)

theorem p125761619 : Nat.Prime 125761619 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,62880809])
    ⟨p2,p62880809,True.intro⟩ (by decide +kernel)

theorem p125986843 : Nat.Prime 125986843 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,3,569,12301])
    ⟨p2,p3,p3,p569,p12301,True.intro⟩ (by decide +kernel)

theorem p126197597 : Nat.Prime 126197597 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,7,17,23,11527])
    ⟨p2,p2,p7,p17,p23,p11527,True.intro⟩ (by decide +kernel)

theorem p126291859 : Nat.Prime 126291859 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,7,11,273359])
    ⟨p2,p3,p7,p11,p273359,True.intro⟩ (by decide +kernel)

theorem p126372899 : Nat.Prime 126372899 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,63186449])
    ⟨p2,p63186449,True.intro⟩ (by decide +kernel)

theorem p126571877 : Nat.Prime 126571877 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,43,735883])
    ⟨p2,p2,p43,p735883,True.intro⟩ (by decide +kernel)

theorem p127022029 : Nat.Prime 127022029 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,7,17,88951])
    ⟨p2,p2,p3,p7,p17,p88951,True.intro⟩ (by decide +kernel)

theorem p127024043 : Nat.Prime 127024043 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,63512021])
    ⟨p2,p63512021,True.intro⟩ (by decide +kernel)

theorem p127034003 : Nat.Prime 127034003 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,63517001])
    ⟨p2,p63517001,True.intro⟩ (by decide +kernel)

theorem p127365331 : Nat.Prime 127365331 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,5,4245511])
    ⟨p2,p3,p5,p4245511,True.intro⟩ (by decide +kernel)

theorem p127903513 : Nat.Prime 127903513 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,2,2,3,11,17,28499])
    ⟨p2,p2,p2,p3,p11,p17,p28499,True.intro⟩ (by decide +kernel)

theorem p128646689 : Nat.Prime 128646689 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,53,75853])
    ⟨p2,p2,p2,p2,p2,p53,p75853,True.intro⟩ (by decide +kernel)

theorem p128656193 : Nat.Prime 128656193 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,2,7,287179])
    ⟨p2,p2,p2,p2,p2,p2,p7,p287179,True.intro⟩ (by decide +kernel)

theorem p129140491 : Nat.Prime 129140491 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,5,47,67,1367])
    ⟨p2,p3,p5,p47,p67,p1367,True.intro⟩ (by decide +kernel)

theorem p129168869 : Nat.Prime 129168869 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,911,35447])
    ⟨p2,p2,p911,p35447,True.intro⟩ (by decide +kernel)

theorem p129711221 : Nat.Prime 129711221 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,5,43,150827])
    ⟨p2,p2,p5,p43,p150827,True.intro⟩ (by decide +kernel)

theorem p130081541 : Nat.Prime 130081541 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,5,6504077])
    ⟨p2,p2,p5,p6504077,True.intro⟩ (by decide +kernel)

theorem p130549789 : Nat.Prime 130549789 :=
  prime_packet (g:=6) (width:=28) (qs:=[2,2,3,3,3626383])
    ⟨p2,p2,p3,p3,p3626383,True.intro⟩ (by decide +kernel)

theorem p131231411 : Nat.Prime 131231411 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,1481,8861])
    ⟨p2,p5,p1481,p8861,True.intro⟩ (by decide +kernel)

theorem p131487539 : Nat.Prime 131487539 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,7,13,722459])
    ⟨p2,p7,p13,p722459,True.intro⟩ (by decide +kernel)

theorem p131699627 : Nat.Prime 131699627 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,41,41,43,911])
    ⟨p2,p41,p41,p43,p911,True.intro⟩ (by decide +kernel)

theorem p132026621 : Nat.Prime 132026621 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,5,11,571,1051])
    ⟨p2,p2,p5,p11,p571,p1051,True.intro⟩ (by decide +kernel)

theorem p132152773 : Nat.Prime 132152773 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,11012731])
    ⟨p2,p2,p3,p11012731,True.intro⟩ (by decide +kernel)

theorem p132361553 : Nat.Prime 132361553 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,8272597])
    ⟨p2,p2,p2,p2,p8272597,True.intro⟩ (by decide +kernel)

theorem p132593683 : Nat.Prime 132593683 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,13,13,43,3041])
    ⟨p2,p3,p13,p13,p43,p3041,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

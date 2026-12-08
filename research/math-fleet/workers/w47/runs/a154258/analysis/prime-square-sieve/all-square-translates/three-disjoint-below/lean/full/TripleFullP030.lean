import AllSquareTriples
import TripleFullP000
import TripleFullP003
import TripleFullP005
import TripleFullP004
import TripleFullP013
import TripleFullP001
import TripleFullP002
import TripleFullP006
import TripleFullP021
import TripleFullP009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p42773 : Nat.Prime 42773 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,17,17,37])
    ⟨p2,p2,p17,p17,p37,True.intro⟩ (by decide +kernel)

theorem p42821 : Nat.Prime 42821 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,2141])
    ⟨p2,p2,p5,p2141,True.intro⟩ (by decide +kernel)

theorem p42853 : Nat.Prime 42853 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3571])
    ⟨p2,p2,p3,p3571,True.intro⟩ (by decide +kernel)

theorem p42923 : Nat.Prime 42923 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,1951])
    ⟨p2,p11,p1951,True.intro⟩ (by decide +kernel)

theorem p42929 : Nat.Prime 42929 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2683])
    ⟨p2,p2,p2,p2,p2683,True.intro⟩ (by decide +kernel)

theorem p42967 : Nat.Prime 42967 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,7,11,31])
    ⟨p2,p3,p3,p7,p11,p31,True.intro⟩ (by decide +kernel)

theorem p43003 : Nat.Prime 43003 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,2389])
    ⟨p2,p3,p3,p2389,True.intro⟩ (by decide +kernel)

theorem p43013 : Nat.Prime 43013 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10753])
    ⟨p2,p2,p10753,True.intro⟩ (by decide +kernel)

theorem p43067 : Nat.Prime 43067 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,61,353])
    ⟨p2,p61,p353,True.intro⟩ (by decide +kernel)

theorem p43103 : Nat.Prime 43103 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,23,937])
    ⟨p2,p23,p937,True.intro⟩ (by decide +kernel)

theorem p43117 : Nat.Prime 43117 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3593])
    ⟨p2,p2,p3,p3593,True.intro⟩ (by decide +kernel)

theorem p43151 : Nat.Prime 43151 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,5,863])
    ⟨p2,p5,p5,p863,True.intro⟩ (by decide +kernel)

theorem p43177 : Nat.Prime 43177 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,7,257])
    ⟨p2,p2,p2,p3,p7,p257,True.intro⟩ (by decide +kernel)

theorem p43237 : Nat.Prime 43237 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1201])
    ⟨p2,p2,p3,p3,p1201,True.intro⟩ (by decide +kernel)

theorem p43283 : Nat.Prime 43283 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,17,19,67])
    ⟨p2,p17,p19,p67,True.intro⟩ (by decide +kernel)

theorem p43313 : Nat.Prime 43313 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2707])
    ⟨p2,p2,p2,p2,p2707,True.intro⟩ (by decide +kernel)

theorem p43391 : Nat.Prime 43391 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,5,4339])
    ⟨p2,p5,p4339,True.intro⟩ (by decide +kernel)

theorem p43397 : Nat.Prime 43397 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,571])
    ⟨p2,p2,p19,p571,True.intro⟩ (by decide +kernel)

theorem p43457 : Nat.Prime 43457 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,7,97])
    ⟨p2,p2,p2,p2,p2,p2,p7,p97,True.intro⟩ (by decide +kernel)

theorem p43487 : Nat.Prime 43487 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,17,1279])
    ⟨p2,p17,p1279,True.intro⟩ (by decide +kernel)

theorem p43517 : Nat.Prime 43517 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,23,43])
    ⟨p2,p2,p11,p23,p43,True.intro⟩ (by decide +kernel)

theorem p43541 : Nat.Prime 43541 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,7,311])
    ⟨p2,p2,p5,p7,p311,True.intro⟩ (by decide +kernel)

theorem p43577 : Nat.Prime 43577 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,13,419])
    ⟨p2,p2,p2,p13,p419,True.intro⟩ (by decide +kernel)

theorem p43579 : Nat.Prime 43579 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,3,269])
    ⟨p2,p3,p3,p3,p3,p269,True.intro⟩ (by decide +kernel)

theorem p43591 : Nat.Prime 43591 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,3,5,1453])
    ⟨p2,p3,p5,p1453,True.intro⟩ (by decide +kernel)

theorem p43627 : Nat.Prime 43627 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,11,661])
    ⟨p2,p3,p11,p661,True.intro⟩ (by decide +kernel)

theorem p43777 : Nat.Prime 43777 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,2,2,3,3,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p19,True.intro⟩ (by decide +kernel)

theorem p43787 : Nat.Prime 43787 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,21893])
    ⟨p2,p21893,True.intro⟩ (by decide +kernel)

theorem p43867 : Nat.Prime 43867 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,2437])
    ⟨p2,p3,p3,p2437,True.intro⟩ (by decide +kernel)

theorem p43889 : Nat.Prime 43889 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,13,211])
    ⟨p2,p2,p2,p2,p13,p211,True.intro⟩ (by decide +kernel)

theorem p43891 : Nat.Prime 43891 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,7,11,19])
    ⟨p2,p3,p5,p7,p11,p19,True.intro⟩ (by decide +kernel)

theorem p43961 : Nat.Prime 43961 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,2,5,7,157])
    ⟨p2,p2,p2,p5,p7,p157,True.intro⟩ (by decide +kernel)

theorem p43969 : Nat.Prime 43969 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,2,2,3,229])
    ⟨p2,p2,p2,p2,p2,p2,p3,p229,True.intro⟩ (by decide +kernel)

theorem p43997 : Nat.Prime 43997 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,17,647])
    ⟨p2,p2,p17,p647,True.intro⟩ (by decide +kernel)

theorem p44017 : Nat.Prime 44017 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,7,131])
    ⟨p2,p2,p2,p2,p3,p7,p131,True.intro⟩ (by decide +kernel)

theorem p44029 : Nat.Prime 44029 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,3,1223])
    ⟨p2,p2,p3,p3,p1223,True.intro⟩ (by decide +kernel)

theorem p44053 : Nat.Prime 44053 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3671])
    ⟨p2,p2,p3,p3671,True.intro⟩ (by decide +kernel)

theorem p44059 : Nat.Prime 44059 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,1049])
    ⟨p2,p3,p7,p1049,True.intro⟩ (by decide +kernel)

theorem p44089 : Nat.Prime 44089 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,3,11,167])
    ⟨p2,p2,p2,p3,p11,p167,True.intro⟩ (by decide +kernel)

theorem p44123 : Nat.Prime 44123 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,13,1697])
    ⟨p2,p13,p1697,True.intro⟩ (by decide +kernel)

theorem p44189 : Nat.Prime 44189 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11047])
    ⟨p2,p2,p11047,True.intro⟩ (by decide +kernel)

theorem p44257 : Nat.Prime 44257 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,3,461])
    ⟨p2,p2,p2,p2,p2,p3,p461,True.intro⟩ (by decide +kernel)

theorem p44273 : Nat.Prime 44273 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2767])
    ⟨p2,p2,p2,p2,p2767,True.intro⟩ (by decide +kernel)

theorem p44279 : Nat.Prime 44279 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,13,13,131])
    ⟨p2,p13,p13,p131,True.intro⟩ (by decide +kernel)

theorem p44371 : Nat.Prime 44371 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,5,17,29])
    ⟨p2,p3,p3,p5,p17,p29,True.intro⟩ (by decide +kernel)

theorem p44453 : Nat.Prime 44453 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11113])
    ⟨p2,p2,p11113,True.intro⟩ (by decide +kernel)

theorem p44491 : Nat.Prime 44491 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,3,5,1483])
    ⟨p2,p3,p5,p1483,True.intro⟩ (by decide +kernel)

theorem p44501 : Nat.Prime 44501 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,5,5,89])
    ⟨p2,p2,p5,p5,p5,p89,True.intro⟩ (by decide +kernel)

theorem p44507 : Nat.Prime 44507 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,11,17,17])
    ⟨p2,p7,p11,p17,p17,True.intro⟩ (by decide +kernel)

theorem p44531 : Nat.Prime 44531 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,61,73])
    ⟨p2,p5,p61,p73,True.intro⟩ (by decide +kernel)

theorem p44533 : Nat.Prime 44533 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1237])
    ⟨p2,p2,p3,p3,p1237,True.intro⟩ (by decide +kernel)

theorem p44543 : Nat.Prime 44543 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,22271])
    ⟨p2,p22271,True.intro⟩ (by decide +kernel)

theorem p44549 : Nat.Prime 44549 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,37,43])
    ⟨p2,p2,p7,p37,p43,True.intro⟩ (by decide +kernel)

theorem p44579 : Nat.Prime 44579 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,31,719])
    ⟨p2,p31,p719,True.intro⟩ (by decide +kernel)

theorem p44587 : Nat.Prime 44587 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,2477])
    ⟨p2,p3,p3,p2477,True.intro⟩ (by decide +kernel)

theorem p44623 : Nat.Prime 44623 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,37,67])
    ⟨p2,p3,p3,p37,p67,True.intro⟩ (by decide +kernel)

theorem p44687 : Nat.Prime 44687 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,22343])
    ⟨p2,p22343,True.intro⟩ (by decide +kernel)

theorem p44699 : Nat.Prime 44699 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,22349])
    ⟨p2,p22349,True.intro⟩ (by decide +kernel)

theorem p44777 : Nat.Prime 44777 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,29,193])
    ⟨p2,p2,p2,p29,p193,True.intro⟩ (by decide +kernel)

theorem p44789 : Nat.Prime 44789 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11197])
    ⟨p2,p2,p11197,True.intro⟩ (by decide +kernel)

theorem p44839 : Nat.Prime 44839 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,47,53])
    ⟨p2,p3,p3,p47,p53,True.intro⟩ (by decide +kernel)

theorem p44879 : Nat.Prime 44879 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,19,1181])
    ⟨p2,p19,p1181,True.intro⟩ (by decide +kernel)

theorem p44909 : Nat.Prime 44909 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,103,109])
    ⟨p2,p2,p103,p109,True.intro⟩ (by decide +kernel)

theorem p44959 : Nat.Prime 44959 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,59,127])
    ⟨p2,p3,p59,p127,True.intro⟩ (by decide +kernel)

theorem p45127 : Nat.Prime 45127 :=
  prime_packet (g:=12) (width:=17) (qs:=[2,3,3,23,109])
    ⟨p2,p3,p3,p23,p109,True.intro⟩ (by decide +kernel)

theorem p45137 : Nat.Prime 45137 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,7,13,31])
    ⟨p2,p2,p2,p2,p7,p13,p31,True.intro⟩ (by decide +kernel)

theorem p45161 : Nat.Prime 45161 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,1129])
    ⟨p2,p2,p2,p5,p1129,True.intro⟩ (by decide +kernel)

theorem p45179 : Nat.Prime 45179 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,7,7,461])
    ⟨p2,p7,p7,p461,True.intro⟩ (by decide +kernel)

theorem p45247 : Nat.Prime 45247 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,7541])
    ⟨p2,p3,p7541,True.intro⟩ (by decide +kernel)

theorem p45263 : Nat.Prime 45263 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,53,61])
    ⟨p2,p7,p53,p61,True.intro⟩ (by decide +kernel)

theorem p45293 : Nat.Prime 45293 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13,13,67])
    ⟨p2,p2,p13,p13,p67,True.intro⟩ (by decide +kernel)

theorem p45317 : Nat.Prime 45317 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11329])
    ⟨p2,p2,p11329,True.intro⟩ (by decide +kernel)

theorem p45319 : Nat.Prime 45319 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,13,83])
    ⟨p2,p3,p7,p13,p83,True.intro⟩ (by decide +kernel)

theorem p45329 : Nat.Prime 45329 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2833])
    ⟨p2,p2,p2,p2,p2833,True.intro⟩ (by decide +kernel)

theorem p45403 : Nat.Prime 45403 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,23,47])
    ⟨p2,p3,p7,p23,p47,True.intro⟩ (by decide +kernel)

theorem p45427 : Nat.Prime 45427 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,67,113])
    ⟨p2,p3,p67,p113,True.intro⟩ (by decide +kernel)

theorem p45433 : Nat.Prime 45433 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,3,631])
    ⟨p2,p2,p2,p3,p3,p631,True.intro⟩ (by decide +kernel)

theorem p45481 : Nat.Prime 45481 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,3,5,379])
    ⟨p2,p2,p2,p3,p5,p379,True.intro⟩ (by decide +kernel)

theorem p45523 : Nat.Prime 45523 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,3,281])
    ⟨p2,p3,p3,p3,p3,p281,True.intro⟩ (by decide +kernel)

theorem p45557 : Nat.Prime 45557 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,7,1627])
    ⟨p2,p2,p7,p1627,True.intro⟩ (by decide +kernel)

theorem p45587 : Nat.Prime 45587 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,23,991])
    ⟨p2,p23,p991,True.intro⟩ (by decide +kernel)

theorem p45589 : Nat.Prime 45589 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,29,131])
    ⟨p2,p2,p3,p29,p131,True.intro⟩ (by decide +kernel)

theorem p45599 : Nat.Prime 45599 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,3257])
    ⟨p2,p7,p3257,True.intro⟩ (by decide +kernel)

theorem p45641 : Nat.Prime 45641 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,5,7,163])
    ⟨p2,p2,p2,p5,p7,p163,True.intro⟩ (by decide +kernel)

theorem p45667 : Nat.Prime 45667 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,43,59])
    ⟨p2,p3,p3,p43,p59,True.intro⟩ (by decide +kernel)

theorem p45677 : Nat.Prime 45677 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,601])
    ⟨p2,p2,p19,p601,True.intro⟩ (by decide +kernel)

theorem p45691 : Nat.Prime 45691 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,5,1523])
    ⟨p2,p3,p5,p1523,True.intro⟩ (by decide +kernel)

theorem p45751 : Nat.Prime 45751 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,5,61])
    ⟨p2,p3,p5,p5,p5,p61,True.intro⟩ (by decide +kernel)

theorem p45949 : Nat.Prime 45949 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,7,547])
    ⟨p2,p2,p3,p7,p547,True.intro⟩ (by decide +kernel)

theorem p45971 : Nat.Prime 45971 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,4597])
    ⟨p2,p5,p4597,True.intro⟩ (by decide +kernel)

theorem p45979 : Nat.Prime 45979 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,79,97])
    ⟨p2,p3,p79,p97,True.intro⟩ (by decide +kernel)

theorem p46051 : Nat.Prime 46051 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,307])
    ⟨p2,p3,p5,p5,p307,True.intro⟩ (by decide +kernel)

theorem p46171 : Nat.Prime 46171 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,3,3,5,19])
    ⟨p2,p3,p3,p3,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p46273 : Nat.Prime 46273 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,3,241])
    ⟨p2,p2,p2,p2,p2,p2,p3,p241,True.intro⟩ (by decide +kernel)

theorem p46327 : Nat.Prime 46327 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,1103])
    ⟨p2,p3,p7,p1103,True.intro⟩ (by decide +kernel)

theorem p46337 : Nat.Prime 46337 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,2,181])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p181,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

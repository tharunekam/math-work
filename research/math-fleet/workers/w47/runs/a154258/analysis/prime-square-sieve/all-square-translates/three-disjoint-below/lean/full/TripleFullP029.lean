import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP003
import TripleFullP002
import TripleFullP005
import TripleFullP004
import TripleFullP012
import TripleFullP020
import TripleFullP009
import TripleFullP007

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p39821 : Nat.Prime 39821 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,11,181])
    ⟨p2,p2,p5,p11,p181,True.intro⟩ (by decide +kernel)

theorem p39857 : Nat.Prime 39857 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,47,53])
    ⟨p2,p2,p2,p2,p47,p53,True.intro⟩ (by decide +kernel)

theorem p39863 : Nat.Prime 39863 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,19,1049])
    ⟨p2,p19,p1049,True.intro⟩ (by decide +kernel)

theorem p39901 : Nat.Prime 39901 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,5,7,19])
    ⟨p2,p2,p3,p5,p5,p7,p19,True.intro⟩ (by decide +kernel)

theorem p39937 : Nat.Prime 39937 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,2,2,2,2,3,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p13,True.intro⟩ (by decide +kernel)

theorem p39979 : Nat.Prime 39979 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,2221])
    ⟨p2,p3,p3,p2221,True.intro⟩ (by decide +kernel)

theorem p40013 : Nat.Prime 40013 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,1429])
    ⟨p2,p2,p7,p1429,True.intro⟩ (by decide +kernel)

theorem p40031 : Nat.Prime 40031 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,5,4003])
    ⟨p2,p5,p4003,True.intro⟩ (by decide +kernel)

theorem p40087 : Nat.Prime 40087 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,17,131])
    ⟨p2,p3,p3,p17,p131,True.intro⟩ (by decide +kernel)

theorem p40099 : Nat.Prime 40099 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,41,163])
    ⟨p2,p3,p41,p163,True.intro⟩ (by decide +kernel)

theorem p40111 : Nat.Prime 40111 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,7,191])
    ⟨p2,p3,p5,p7,p191,True.intro⟩ (by decide +kernel)

theorem p40153 : Nat.Prime 40153 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,7,239])
    ⟨p2,p2,p2,p3,p7,p239,True.intro⟩ (by decide +kernel)

theorem p40283 : Nat.Prime 40283 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,1831])
    ⟨p2,p11,p1831,True.intro⟩ (by decide +kernel)

theorem p40289 : Nat.Prime 40289 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,1259])
    ⟨p2,p2,p2,p2,p2,p1259,True.intro⟩ (by decide +kernel)

theorem p40351 : Nat.Prime 40351 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,269])
    ⟨p2,p3,p5,p5,p269,True.intro⟩ (by decide +kernel)

theorem p40361 : Nat.Prime 40361 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,1009])
    ⟨p2,p2,p2,p5,p1009,True.intro⟩ (by decide +kernel)

theorem p40429 : Nat.Prime 40429 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,3,3,1123])
    ⟨p2,p2,p3,p3,p1123,True.intro⟩ (by decide +kernel)

theorem p40487 : Nat.Prime 40487 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,31,653])
    ⟨p2,p31,p653,True.intro⟩ (by decide +kernel)

theorem p40507 : Nat.Prime 40507 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,43,157])
    ⟨p2,p3,p43,p157,True.intro⟩ (by decide +kernel)

theorem p40529 : Nat.Prime 40529 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,17,149])
    ⟨p2,p2,p2,p2,p17,p149,True.intro⟩ (by decide +kernel)

theorem p40543 : Nat.Prime 40543 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,29,233])
    ⟨p2,p3,p29,p233,True.intro⟩ (by decide +kernel)

theorem p40559 : Nat.Prime 40559 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,2897])
    ⟨p2,p7,p2897,True.intro⟩ (by decide +kernel)

theorem p40577 : Nat.Prime 40577 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,317])
    ⟨p2,p2,p2,p2,p2,p2,p2,p317,True.intro⟩ (by decide +kernel)

theorem p40597 : Nat.Prime 40597 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,17,199])
    ⟨p2,p2,p3,p17,p199,True.intro⟩ (by decide +kernel)

theorem p40637 : Nat.Prime 40637 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10159])
    ⟨p2,p2,p10159,True.intro⟩ (by decide +kernel)

theorem p40693 : Nat.Prime 40693 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3391])
    ⟨p2,p2,p3,p3391,True.intro⟩ (by decide +kernel)

theorem p40751 : Nat.Prime 40751 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,5,5,5,163])
    ⟨p2,p5,p5,p5,p163,True.intro⟩ (by decide +kernel)

theorem p40823 : Nat.Prime 40823 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,20411])
    ⟨p2,p20411,True.intro⟩ (by decide +kernel)

theorem p40853 : Nat.Prime 40853 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,1459])
    ⟨p2,p2,p7,p1459,True.intro⟩ (by decide +kernel)

theorem p40867 : Nat.Prime 40867 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,7,139])
    ⟨p2,p3,p7,p7,p139,True.intro⟩ (by decide +kernel)

theorem p40897 : Nat.Prime 40897 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,3,3,71])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p71,True.intro⟩ (by decide +kernel)

theorem p40927 : Nat.Prime 40927 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,19,359])
    ⟨p2,p3,p19,p359,True.intro⟩ (by decide +kernel)

theorem p40973 : Nat.Prime 40973 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10243])
    ⟨p2,p2,p10243,True.intro⟩ (by decide +kernel)

theorem p41039 : Nat.Prime 41039 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,17,17,71])
    ⟨p2,p17,p17,p71,True.intro⟩ (by decide +kernel)

theorem p41047 : Nat.Prime 41047 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,6841])
    ⟨p2,p3,p6841,True.intro⟩ (by decide +kernel)

theorem p41117 : Nat.Prime 41117 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,541])
    ⟨p2,p2,p19,p541,True.intro⟩ (by decide +kernel)

theorem p41141 : Nat.Prime 41141 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,11,11,17])
    ⟨p2,p2,p5,p11,p11,p17,True.intro⟩ (by decide +kernel)

theorem p41177 : Nat.Prime 41177 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5147])
    ⟨p2,p2,p2,p5147,True.intro⟩ (by decide +kernel)

theorem p41179 : Nat.Prime 41179 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,6863])
    ⟨p2,p3,p6863,True.intro⟩ (by decide +kernel)

theorem p41203 : Nat.Prime 41203 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,7,109])
    ⟨p2,p3,p3,p3,p7,p109,True.intro⟩ (by decide +kernel)

theorem p41221 : Nat.Prime 41221 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,5,229])
    ⟨p2,p2,p3,p3,p5,p229,True.intro⟩ (by decide +kernel)

theorem p41227 : Nat.Prime 41227 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,6871])
    ⟨p2,p3,p6871,True.intro⟩ (by decide +kernel)

theorem p41231 : Nat.Prime 41231 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,7,19,31])
    ⟨p2,p5,p7,p19,p31,True.intro⟩ (by decide +kernel)

theorem p41269 : Nat.Prime 41269 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,19,181])
    ⟨p2,p2,p3,p19,p181,True.intro⟩ (by decide +kernel)

theorem p41333 : Nat.Prime 41333 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10333])
    ⟨p2,p2,p10333,True.intro⟩ (by decide +kernel)

theorem p41519 : Nat.Prime 41519 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,20759])
    ⟨p2,p20759,True.intro⟩ (by decide +kernel)

theorem p41521 : Nat.Prime 41521 :=
  prime_packet (g:=22) (width:=17) (qs:=[2,2,2,2,3,5,173])
    ⟨p2,p2,p2,p2,p3,p5,p173,True.intro⟩ (by decide +kernel)

theorem p41549 : Nat.Prime 41549 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,13,17,47])
    ⟨p2,p2,p13,p17,p47,True.intro⟩ (by decide +kernel)

theorem p41597 : Nat.Prime 41597 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10399])
    ⟨p2,p2,p10399,True.intro⟩ (by decide +kernel)

theorem p41609 : Nat.Prime 41609 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,7,743])
    ⟨p2,p2,p2,p7,p743,True.intro⟩ (by decide +kernel)

theorem p41617 : Nat.Prime 41617 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,3,3,17,17])
    ⟨p2,p2,p2,p2,p3,p3,p17,p17,True.intro⟩ (by decide +kernel)

theorem p41621 : Nat.Prime 41621 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,2081])
    ⟨p2,p2,p5,p2081,True.intro⟩ (by decide +kernel)

theorem p41627 : Nat.Prime 41627 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,13,1601])
    ⟨p2,p13,p1601,True.intro⟩ (by decide +kernel)

theorem p41647 : Nat.Prime 41647 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,631])
    ⟨p2,p3,p11,p631,True.intro⟩ (by decide +kernel)

theorem p41651 : Nat.Prime 41651 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,7,7,17])
    ⟨p2,p5,p5,p7,p7,p17,True.intro⟩ (by decide +kernel)

theorem p41669 : Nat.Prime 41669 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,947])
    ⟨p2,p2,p11,p947,True.intro⟩ (by decide +kernel)

theorem p41681 : Nat.Prime 41681 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,5,521])
    ⟨p2,p2,p2,p2,p5,p521,True.intro⟩ (by decide +kernel)

theorem p41729 : Nat.Prime 41729 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,2,163])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p163,True.intro⟩ (by decide +kernel)

theorem p41759 : Nat.Prime 41759 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,20879])
    ⟨p2,p20879,True.intro⟩ (by decide +kernel)

theorem p41771 : Nat.Prime 41771 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,4177])
    ⟨p2,p5,p4177,True.intro⟩ (by decide +kernel)

theorem p41777 : Nat.Prime 41777 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,7,373])
    ⟨p2,p2,p2,p2,p7,p373,True.intro⟩ (by decide +kernel)

theorem p41851 : Nat.Prime 41851 :=
  prime_packet (g:=15) (width:=17) (qs:=[2,3,3,3,5,5,31])
    ⟨p2,p3,p3,p3,p5,p5,p31,True.intro⟩ (by decide +kernel)

theorem p41893 : Nat.Prime 41893 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3491])
    ⟨p2,p2,p3,p3491,True.intro⟩ (by decide +kernel)

theorem p41903 : Nat.Prime 41903 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,41,73])
    ⟨p2,p7,p41,p73,True.intro⟩ (by decide +kernel)

theorem p41911 : Nat.Prime 41911 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,11,127])
    ⟨p2,p3,p5,p11,p127,True.intro⟩ (by decide +kernel)

theorem p41957 : Nat.Prime 41957 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,17,617])
    ⟨p2,p2,p17,p617,True.intro⟩ (by decide +kernel)

theorem p41959 : Nat.Prime 41959 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,3,3,7,37])
    ⟨p2,p3,p3,p3,p3,p7,p37,True.intro⟩ (by decide +kernel)

theorem p41969 : Nat.Prime 41969 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,43,61])
    ⟨p2,p2,p2,p2,p43,p61,True.intro⟩ (by decide +kernel)

theorem p41983 : Nat.Prime 41983 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,6997])
    ⟨p2,p3,p6997,True.intro⟩ (by decide +kernel)

theorem p42019 : Nat.Prime 42019 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,47,149])
    ⟨p2,p3,p47,p149,True.intro⟩ (by decide +kernel)

theorem p42073 : Nat.Prime 42073 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1753])
    ⟨p2,p2,p2,p3,p1753,True.intro⟩ (by decide +kernel)

theorem p42089 : Nat.Prime 42089 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5261])
    ⟨p2,p2,p2,p5261,True.intro⟩ (by decide +kernel)

theorem p42101 : Nat.Prime 42101 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,5,421])
    ⟨p2,p2,p5,p5,p421,True.intro⟩ (by decide +kernel)

theorem p42131 : Nat.Prime 42131 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,11,383])
    ⟨p2,p5,p11,p383,True.intro⟩ (by decide +kernel)

theorem p42139 : Nat.Prime 42139 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,2341])
    ⟨p2,p3,p3,p2341,True.intro⟩ (by decide +kernel)

theorem p42157 : Nat.Prime 42157 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1171])
    ⟨p2,p2,p3,p3,p1171,True.intro⟩ (by decide +kernel)

theorem p42179 : Nat.Prime 42179 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,21089])
    ⟨p2,p21089,True.intro⟩ (by decide +kernel)

theorem p42223 : Nat.Prime 42223 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,31,227])
    ⟨p2,p3,p31,p227,True.intro⟩ (by decide +kernel)

theorem p42239 : Nat.Prime 42239 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,7,431])
    ⟨p2,p7,p7,p431,True.intro⟩ (by decide +kernel)

theorem p42257 : Nat.Prime 42257 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,19,139])
    ⟨p2,p2,p2,p2,p19,p139,True.intro⟩ (by decide +kernel)

theorem p42307 : Nat.Prime 42307 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,641])
    ⟨p2,p3,p11,p641,True.intro⟩ (by decide +kernel)

theorem p42349 : Nat.Prime 42349 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3529])
    ⟨p2,p2,p3,p3529,True.intro⟩ (by decide +kernel)

theorem p42403 : Nat.Prime 42403 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,37,191])
    ⟨p2,p3,p37,p191,True.intro⟩ (by decide +kernel)

theorem p42409 : Nat.Prime 42409 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,2,3,3,19,31])
    ⟨p2,p2,p2,p3,p3,p19,p31,True.intro⟩ (by decide +kernel)

theorem p42451 : Nat.Prime 42451 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,283])
    ⟨p2,p3,p5,p5,p283,True.intro⟩ (by decide +kernel)

theorem p42487 : Nat.Prime 42487 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,73,97])
    ⟨p2,p3,p73,p97,True.intro⟩ (by decide +kernel)

theorem p42491 : Nat.Prime 42491 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,7,607])
    ⟨p2,p5,p7,p607,True.intro⟩ (by decide +kernel)

theorem p42569 : Nat.Prime 42569 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,17,313])
    ⟨p2,p2,p2,p17,p313,True.intro⟩ (by decide +kernel)

theorem p42589 : Nat.Prime 42589 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,7,13,13])
    ⟨p2,p2,p3,p3,p7,p13,p13,True.intro⟩ (by decide +kernel)

theorem p42643 : Nat.Prime 42643 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,23,103])
    ⟨p2,p3,p3,p23,p103,True.intro⟩ (by decide +kernel)

theorem p42683 : Nat.Prime 42683 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,21341])
    ⟨p2,p21341,True.intro⟩ (by decide +kernel)

theorem p42697 : Nat.Prime 42697 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,593])
    ⟨p2,p2,p2,p3,p3,p593,True.intro⟩ (by decide +kernel)

theorem p42701 : Nat.Prime 42701 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,5,7,61])
    ⟨p2,p2,p5,p5,p7,p61,True.intro⟩ (by decide +kernel)

theorem p42709 : Nat.Prime 42709 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,3559])
    ⟨p2,p2,p3,p3559,True.intro⟩ (by decide +kernel)

theorem p42737 : Nat.Prime 42737 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2671])
    ⟨p2,p2,p2,p2,p2671,True.intro⟩ (by decide +kernel)

theorem p42743 : Nat.Prime 42743 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,43,71])
    ⟨p2,p7,p43,p71,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

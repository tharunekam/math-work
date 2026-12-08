import AllSquareTriples
import TripleFullP000
import TripleFullP037
import TripleFullP023
import TripleFullP013
import TripleFullP015
import TripleFullP007
import TripleFullP001
import TripleFullP002
import TripleFullP006
import TripleFullP038
import TripleFullP028
import TripleFullP019
import TripleFullP029
import TripleFullP003
import TripleFullP005
import TripleFullP011
import TripleFullP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p154943 : Nat.Prime 154943 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,77471])
    ⟨p2,p77471,True.intro⟩ (by decide +kernel)

theorem p155047 : Nat.Prime 155047 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,25841])
    ⟨p2,p3,p25841,True.intro⟩ (by decide +kernel)

theorem p155203 : Nat.Prime 155203 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,25867])
    ⟨p2,p3,p25867,True.intro⟩ (by decide +kernel)

theorem p155231 : Nat.Prime 155231 :=
  prime_packet (g:=19) (width:=19) (qs:=[2,5,19,19,43])
    ⟨p2,p5,p19,p19,p43,True.intro⟩ (by decide +kernel)

theorem p155303 : Nat.Prime 155303 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,7,11093])
    ⟨p2,p7,p11093,True.intro⟩ (by decide +kernel)

theorem p155381 : Nat.Prime 155381 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,17,457])
    ⟨p2,p2,p5,p17,p457,True.intro⟩ (by decide +kernel)

theorem p155383 : Nat.Prime 155383 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,19,29,47])
    ⟨p2,p3,p19,p29,p47,True.intro⟩ (by decide +kernel)

theorem p155501 : Nat.Prime 155501 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,5,311])
    ⟨p2,p2,p5,p5,p5,p311,True.intro⟩ (by decide +kernel)

theorem p155509 : Nat.Prime 155509 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,12959])
    ⟨p2,p2,p3,p12959,True.intro⟩ (by decide +kernel)

theorem p155521 : Nat.Prime 155521 :=
  prime_packet (g:=34) (width:=19) (qs:=[2,2,2,2,2,2,2,3,3,3,3,3,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p5,True.intro⟩ (by decide +kernel)

theorem p155671 : Nat.Prime 155671 :=
  prime_packet (g:=21) (width:=19) (qs:=[2,3,5,5189])
    ⟨p2,p3,p5,p5189,True.intro⟩ (by decide +kernel)

theorem p155689 : Nat.Prime 155689 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,3,13,499])
    ⟨p2,p2,p2,p3,p13,p499,True.intro⟩ (by decide +kernel)

theorem p155809 : Nat.Prime 155809 :=
  prime_packet (g:=14) (width:=19) (qs:=[2,2,2,2,2,3,3,541])
    ⟨p2,p2,p2,p2,p2,p3,p3,p541,True.intro⟩ (by decide +kernel)

theorem p155863 : Nat.Prime 155863 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,7,1237])
    ⟨p2,p3,p3,p7,p1237,True.intro⟩ (by decide +kernel)

theorem p155893 : Nat.Prime 155893 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,11,1181])
    ⟨p2,p2,p3,p11,p1181,True.intro⟩ (by decide +kernel)

theorem p156019 : Nat.Prime 156019 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,26003])
    ⟨p2,p3,p26003,True.intro⟩ (by decide +kernel)

theorem p156131 : Nat.Prime 156131 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,13,1201])
    ⟨p2,p5,p13,p1201,True.intro⟩ (by decide +kernel)

theorem p156361 : Nat.Prime 156361 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,3,5,1303])
    ⟨p2,p2,p2,p3,p5,p1303,True.intro⟩ (by decide +kernel)

theorem p156421 : Nat.Prime 156421 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,3,3,5,11,79])
    ⟨p2,p2,p3,p3,p5,p11,p79,True.intro⟩ (by decide +kernel)

theorem p156601 : Nat.Prime 156601 :=
  prime_packet (g:=41) (width:=19) (qs:=[2,2,2,3,3,3,5,5,29])
    ⟨p2,p2,p2,p3,p3,p3,p5,p5,p29,True.intro⟩ (by decide +kernel)

theorem p156703 : Nat.Prime 156703 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,7,7,13,41])
    ⟨p2,p3,p7,p7,p13,p41,True.intro⟩ (by decide +kernel)

theorem p156841 : Nat.Prime 156841 :=
  prime_packet (g:=14) (width:=19) (qs:=[2,2,2,3,5,1307])
    ⟨p2,p2,p2,p3,p5,p1307,True.intro⟩ (by decide +kernel)

theorem p157109 : Nat.Prime 157109 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,31,181])
    ⟨p2,p2,p7,p31,p181,True.intro⟩ (by decide +kernel)

theorem p157291 : Nat.Prime 157291 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,7,7,107])
    ⟨p2,p3,p5,p7,p7,p107,True.intro⟩ (by decide +kernel)

theorem p157627 : Nat.Prime 157627 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,3,3,7,139])
    ⟨p2,p3,p3,p3,p3,p7,p139,True.intro⟩ (by decide +kernel)

theorem p157649 : Nat.Prime 157649 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,59,167])
    ⟨p2,p2,p2,p2,p59,p167,True.intro⟩ (by decide +kernel)

theorem p157747 : Nat.Prime 157747 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,61,431])
    ⟨p2,p3,p61,p431,True.intro⟩ (by decide +kernel)

theorem p157793 : Nat.Prime 157793 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,4931])
    ⟨p2,p2,p2,p2,p2,p4931,True.intro⟩ (by decide +kernel)

theorem p157799 : Nat.Prime 157799 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,257,307])
    ⟨p2,p257,p307,True.intro⟩ (by decide +kernel)

theorem p158363 : Nat.Prime 158363 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,79181])
    ⟨p2,p79181,True.intro⟩ (by decide +kernel)

theorem p158429 : Nat.Prime 158429 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,39607])
    ⟨p2,p2,p39607,True.intro⟩ (by decide +kernel)

theorem p158573 : Nat.Prime 158573 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,29,1367])
    ⟨p2,p2,p29,p1367,True.intro⟩ (by decide +kernel)

theorem p158749 : Nat.Prime 158749 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,13229])
    ⟨p2,p2,p3,p13229,True.intro⟩ (by decide +kernel)

theorem p158863 : Nat.Prime 158863 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,11,29,83])
    ⟨p2,p3,p11,p29,p83,True.intro⟩ (by decide +kernel)

theorem p158867 : Nat.Prime 158867 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,79433])
    ⟨p2,p79433,True.intro⟩ (by decide +kernel)

theorem p159059 : Nat.Prime 159059 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,67,1187])
    ⟨p2,p67,p1187,True.intro⟩ (by decide +kernel)

theorem p159667 : Nat.Prime 159667 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,13,23,89])
    ⟨p2,p3,p13,p23,p89,True.intro⟩ (by decide +kernel)

theorem p159799 : Nat.Prime 159799 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,26633])
    ⟨p2,p3,p26633,True.intro⟩ (by decide +kernel)

theorem p159871 : Nat.Prime 159871 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,5,73,73])
    ⟨p2,p3,p5,p73,p73,True.intro⟩ (by decide +kernel)

theorem p159977 : Nat.Prime 159977 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,19997])
    ⟨p2,p2,p2,p19997,True.intro⟩ (by decide +kernel)

theorem p160001 : Nat.Prime 160001 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,2,5,5,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p160073 : Nat.Prime 160073 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,11,17,107])
    ⟨p2,p2,p2,p11,p17,p107,True.intro⟩ (by decide +kernel)

theorem p160117 : Nat.Prime 160117 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,11,1213])
    ⟨p2,p2,p3,p11,p1213,True.intro⟩ (by decide +kernel)

theorem p160309 : Nat.Prime 160309 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,61,73])
    ⟨p2,p2,p3,p3,p61,p73,True.intro⟩ (by decide +kernel)

theorem p160481 : Nat.Prime 160481 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,5,17,59])
    ⟨p2,p2,p2,p2,p2,p5,p17,p59,True.intro⟩ (by decide +kernel)

theorem p160619 : Nat.Prime 160619 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,80309])
    ⟨p2,p80309,True.intro⟩ (by decide +kernel)

theorem p160651 : Nat.Prime 160651 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,3,5,5,7,17])
    ⟨p2,p3,p3,p3,p5,p5,p7,p17,True.intro⟩ (by decide +kernel)

theorem p160663 : Nat.Prime 160663 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,26777])
    ⟨p2,p3,p26777,True.intro⟩ (by decide +kernel)

theorem p160687 : Nat.Prime 160687 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,3,79,113])
    ⟨p2,p3,p3,p79,p113,True.intro⟩ (by decide +kernel)

theorem p160751 : Nat.Prime 160751 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,5,5,5,643])
    ⟨p2,p5,p5,p5,p643,True.intro⟩ (by decide +kernel)

theorem p160933 : Nat.Prime 160933 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,13411])
    ⟨p2,p2,p3,p13411,True.intro⟩ (by decide +kernel)

theorem p161047 : Nat.Prime 161047 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,23,389])
    ⟨p2,p3,p3,p23,p389,True.intro⟩ (by decide +kernel)

theorem p161167 : Nat.Prime 161167 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,26861])
    ⟨p2,p3,p26861,True.intro⟩ (by decide +kernel)

theorem p161459 : Nat.Prime 161459 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,11,41,179])
    ⟨p2,p11,p41,p179,True.intro⟩ (by decide +kernel)

theorem p161717 : Nat.Prime 161717 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,40429])
    ⟨p2,p2,p40429,True.intro⟩ (by decide +kernel)

theorem p161771 : Nat.Prime 161771 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,5,7,2311])
    ⟨p2,p5,p7,p2311,True.intro⟩ (by decide +kernel)

theorem p161783 : Nat.Prime 161783 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,23,3517])
    ⟨p2,p23,p3517,True.intro⟩ (by decide +kernel)

theorem p161807 : Nat.Prime 161807 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,17,4759])
    ⟨p2,p17,p4759,True.intro⟩ (by decide +kernel)

theorem p161969 : Nat.Prime 161969 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,53,191])
    ⟨p2,p2,p2,p2,p53,p191,True.intro⟩ (by decide +kernel)

theorem p161983 : Nat.Prime 161983 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,8999])
    ⟨p2,p3,p3,p8999,True.intro⟩ (by decide +kernel)

theorem p162007 : Nat.Prime 162007 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,13,31,67])
    ⟨p2,p3,p13,p31,p67,True.intro⟩ (by decide +kernel)

theorem p162053 : Nat.Prime 162053 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,29,127])
    ⟨p2,p2,p11,p29,p127,True.intro⟩ (by decide +kernel)

theorem p162109 : Nat.Prime 162109 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,19,79])
    ⟨p2,p2,p3,p3,p3,p19,p79,True.intro⟩ (by decide +kernel)

theorem p162517 : Nat.Prime 162517 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,29,467])
    ⟨p2,p2,p3,p29,p467,True.intro⟩ (by decide +kernel)

theorem p162529 : Nat.Prime 162529 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,1693])
    ⟨p2,p2,p2,p2,p2,p3,p1693,True.intro⟩ (by decide +kernel)

theorem p162691 : Nat.Prime 162691 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,5,11,17,29])
    ⟨p2,p3,p5,p11,p17,p29,True.intro⟩ (by decide +kernel)

theorem p162821 : Nat.Prime 162821 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,5,7,1163])
    ⟨p2,p2,p5,p7,p1163,True.intro⟩ (by decide +kernel)

theorem p162859 : Nat.Prime 162859 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,27143])
    ⟨p2,p3,p27143,True.intro⟩ (by decide +kernel)

theorem p162881 : Nat.Prime 162881 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,2,2,2,5,509])
    ⟨p2,p2,p2,p2,p2,p2,p5,p509,True.intro⟩ (by decide +kernel)

theorem p162907 : Nat.Prime 162907 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,19,1429])
    ⟨p2,p3,p19,p1429,True.intro⟩ (by decide +kernel)

theorem p162973 : Nat.Prime 162973 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,3,503])
    ⟨p2,p2,p3,p3,p3,p3,p503,True.intro⟩ (by decide +kernel)

theorem p163169 : Nat.Prime 163169 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,5099])
    ⟨p2,p2,p2,p2,p2,p5099,True.intro⟩ (by decide +kernel)

theorem p163171 : Nat.Prime 163171 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,5,7,7,37])
    ⟨p2,p3,p3,p5,p7,p7,p37,True.intro⟩ (by decide +kernel)

theorem p163337 : Nat.Prime 163337 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,17,1201])
    ⟨p2,p2,p2,p17,p1201,True.intro⟩ (by decide +kernel)

theorem p163469 : Nat.Prime 163469 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,40867])
    ⟨p2,p2,p40867,True.intro⟩ (by decide +kernel)

theorem p163481 : Nat.Prime 163481 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,61,67])
    ⟨p2,p2,p2,p5,p61,p67,True.intro⟩ (by decide +kernel)

theorem p163487 : Nat.Prime 163487 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,43,1901])
    ⟨p2,p43,p1901,True.intro⟩ (by decide +kernel)

theorem p163543 : Nat.Prime 163543 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,97,281])
    ⟨p2,p3,p97,p281,True.intro⟩ (by decide +kernel)

theorem p163601 : Nat.Prime 163601 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,2,5,5,409])
    ⟨p2,p2,p2,p2,p5,p5,p409,True.intro⟩ (by decide +kernel)

theorem p163627 : Nat.Prime 163627 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,27271])
    ⟨p2,p3,p27271,True.intro⟩ (by decide +kernel)

theorem p163633 : Nat.Prime 163633 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,7,487])
    ⟨p2,p2,p2,p2,p3,p7,p487,True.intro⟩ (by decide +kernel)

theorem p163643 : Nat.Prime 163643 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,17,4813])
    ⟨p2,p17,p4813,True.intro⟩ (by decide +kernel)

theorem p163811 : Nat.Prime 163811 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,5,16381])
    ⟨p2,p5,p16381,True.intro⟩ (by decide +kernel)

theorem p163853 : Nat.Prime 163853 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,13,23,137])
    ⟨p2,p2,p13,p23,p137,True.intro⟩ (by decide +kernel)

theorem p163909 : Nat.Prime 163909 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,3,3,29,157])
    ⟨p2,p2,p3,p3,p29,p157,True.intro⟩ (by decide +kernel)

theorem p164231 : Nat.Prime 164231 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,11,1493])
    ⟨p2,p5,p11,p1493,True.intro⟩ (by decide +kernel)

theorem p164233 : Nat.Prime 164233 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,2281])
    ⟨p2,p2,p2,p3,p3,p2281,True.intro⟩ (by decide +kernel)

theorem p164249 : Nat.Prime 164249 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,7,419])
    ⟨p2,p2,p2,p7,p7,p419,True.intro⟩ (by decide +kernel)

theorem p164449 : Nat.Prime 164449 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,3,571])
    ⟨p2,p2,p2,p2,p2,p3,p3,p571,True.intro⟩ (by decide +kernel)

theorem p164513 : Nat.Prime 164513 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,53,97])
    ⟨p2,p2,p2,p2,p2,p53,p97,True.intro⟩ (by decide +kernel)

theorem p164663 : Nat.Prime 164663 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,17,29,167])
    ⟨p2,p17,p29,p167,True.intro⟩ (by decide +kernel)

theorem p165211 : Nat.Prime 165211 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,5507])
    ⟨p2,p3,p5,p5507,True.intro⟩ (by decide +kernel)

theorem p165247 : Nat.Prime 165247 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,27541])
    ⟨p2,p3,p27541,True.intro⟩ (by decide +kernel)

theorem p165397 : Nat.Prime 165397 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,7,11,179])
    ⟨p2,p2,p3,p7,p11,p179,True.intro⟩ (by decide +kernel)

theorem p165437 : Nat.Prime 165437 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,59,701])
    ⟨p2,p2,p59,p701,True.intro⟩ (by decide +kernel)

theorem p165617 : Nat.Prime 165617 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,11,941])
    ⟨p2,p2,p2,p2,p11,p941,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

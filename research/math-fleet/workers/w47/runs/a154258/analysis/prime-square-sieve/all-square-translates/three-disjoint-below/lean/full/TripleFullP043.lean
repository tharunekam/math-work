import AllSquareTriples
import TripleFullP000
import TripleFullP024
import TripleFullP001
import TripleFullP002
import TripleFullP009
import TripleFullP033
import TripleFullP003
import TripleFullP004
import TripleFullP006
import TripleFullP010
import TripleFullP007
import TripleFullP019
import TripleFullP011
import TripleFullP012
import TripleFullP013
import TripleFullP034
import TripleFullP025
import TripleFullP008
import TripleFullP005
import TripleFullP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p112237 : Nat.Prime 112237 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,47,199])
    ⟨p2,p2,p3,p47,p199,True.intro⟩ (by decide +kernel)

theorem p112349 : Nat.Prime 112349 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,28087])
    ⟨p2,p2,p28087,True.intro⟩ (by decide +kernel)

theorem p112507 : Nat.Prime 112507 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,17,1103])
    ⟨p2,p3,p17,p1103,True.intro⟩ (by decide +kernel)

theorem p112577 : Nat.Prime 112577 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,1759])
    ⟨p2,p2,p2,p2,p2,p2,p1759,True.intro⟩ (by decide +kernel)

theorem p112583 : Nat.Prime 112583 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,181,311])
    ⟨p2,p181,p311,True.intro⟩ (by decide +kernel)

theorem p112771 : Nat.Prime 112771 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5,7,179])
    ⟨p2,p3,p3,p5,p7,p179,True.intro⟩ (by decide +kernel)

theorem p112799 : Nat.Prime 112799 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,7,7,1151])
    ⟨p2,p7,p7,p1151,True.intro⟩ (by decide +kernel)

theorem p112877 : Nat.Prime 112877 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,28219])
    ⟨p2,p2,p28219,True.intro⟩ (by decide +kernel)

theorem p112913 : Nat.Prime 112913 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7057])
    ⟨p2,p2,p2,p2,p7057,True.intro⟩ (by decide +kernel)

theorem p113027 : Nat.Prime 113027 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,31,1823])
    ⟨p2,p31,p1823,True.intro⟩ (by decide +kernel)

theorem p113051 : Nat.Prime 113051 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,5,5,7,17,19])
    ⟨p2,p5,p5,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p113063 : Nat.Prime 113063 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,56531])
    ⟨p2,p56531,True.intro⟩ (by decide +kernel)

theorem p113081 : Nat.Prime 113081 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,11,257])
    ⟨p2,p2,p2,p5,p11,p257,True.intro⟩ (by decide +kernel)

theorem p113117 : Nat.Prime 113117 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,28279])
    ⟨p2,p2,p28279,True.intro⟩ (by decide +kernel)

theorem p113153 : Nat.Prime 113153 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,2,2,13,17])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p13,p17,True.intro⟩ (by decide +kernel)

theorem p113567 : Nat.Prime 113567 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,56783])
    ⟨p2,p56783,True.intro⟩ (by decide +kernel)

theorem p113591 : Nat.Prime 113591 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,37,307])
    ⟨p2,p5,p37,p307,True.intro⟩ (by decide +kernel)

theorem p113809 : Nat.Prime 113809 :=
  prime_packet (g:=14) (width:=18) (qs:=[2,2,2,2,3,2371])
    ⟨p2,p2,p2,p2,p3,p2371,True.intro⟩ (by decide +kernel)

theorem p114013 : Nat.Prime 114013 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3167])
    ⟨p2,p2,p3,p3,p3167,True.intro⟩ (by decide +kernel)

theorem p114043 : Nat.Prime 114043 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,83,229])
    ⟨p2,p3,p83,p229,True.intro⟩ (by decide +kernel)

theorem p114073 : Nat.Prime 114073 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,7,7,97])
    ⟨p2,p2,p2,p3,p7,p7,p97,True.intro⟩ (by decide +kernel)

theorem p114077 : Nat.Prime 114077 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,19,19,79])
    ⟨p2,p2,p19,p19,p79,True.intro⟩ (by decide +kernel)

theorem p114197 : Nat.Prime 114197 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,28549])
    ⟨p2,p2,p28549,True.intro⟩ (by decide +kernel)

theorem p114259 : Nat.Prime 114259 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,137,139])
    ⟨p2,p3,p137,p139,True.intro⟩ (by decide +kernel)

theorem p114659 : Nat.Prime 114659 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,57329])
    ⟨p2,p57329,True.intro⟩ (by decide +kernel)

theorem p114833 : Nat.Prime 114833 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7177])
    ⟨p2,p2,p2,p2,p7177,True.intro⟩ (by decide +kernel)

theorem p114883 : Nat.Prime 114883 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,41,467])
    ⟨p2,p3,p41,p467,True.intro⟩ (by decide +kernel)

theorem p114889 : Nat.Prime 114889 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,3,4787])
    ⟨p2,p2,p2,p3,p4787,True.intro⟩ (by decide +kernel)

theorem p114901 : Nat.Prime 114901 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,3,5,5,383])
    ⟨p2,p2,p3,p5,p5,p383,True.intro⟩ (by decide +kernel)

theorem p115067 : Nat.Prime 115067 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,8219])
    ⟨p2,p7,p8219,True.intro⟩ (by decide +kernel)

theorem p115127 : Nat.Prime 115127 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,5233])
    ⟨p2,p11,p5233,True.intro⟩ (by decide +kernel)

theorem p115249 : Nat.Prime 115249 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,2,2,2,3,7,7,7,7])
    ⟨p2,p2,p2,p2,p3,p7,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p115279 : Nat.Prime 115279 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,3,19213])
    ⟨p2,p3,p19213,True.intro⟩ (by decide +kernel)

theorem p115321 : Nat.Prime 115321 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,5,31,31])
    ⟨p2,p2,p2,p3,p5,p31,p31,True.intro⟩ (by decide +kernel)

theorem p115327 : Nat.Prime 115327 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,43,149])
    ⟨p2,p3,p3,p43,p149,True.intro⟩ (by decide +kernel)

theorem p115429 : Nat.Prime 115429 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,9619])
    ⟨p2,p2,p3,p9619,True.intro⟩ (by decide +kernel)

theorem p115469 : Nat.Prime 115469 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,28867])
    ⟨p2,p2,p28867,True.intro⟩ (by decide +kernel)

theorem p115589 : Nat.Prime 115589 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,11,37,71])
    ⟨p2,p2,p11,p37,p71,True.intro⟩ (by decide +kernel)

theorem p115601 : Nat.Prime 115601 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,2,5,5,17,17])
    ⟨p2,p2,p2,p2,p5,p5,p17,p17,True.intro⟩ (by decide +kernel)

theorem p115811 : Nat.Prime 115811 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,37,313])
    ⟨p2,p5,p37,p313,True.intro⟩ (by decide +kernel)

theorem p115933 : Nat.Prime 115933 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,9661])
    ⟨p2,p2,p3,p9661,True.intro⟩ (by decide +kernel)

theorem p116101 : Nat.Prime 116101 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,3,3,5,5,43])
    ⟨p2,p2,p3,p3,p3,p5,p5,p43,True.intro⟩ (by decide +kernel)

theorem p116293 : Nat.Prime 116293 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,881])
    ⟨p2,p2,p3,p11,p881,True.intro⟩ (by decide +kernel)

theorem p116657 : Nat.Prime 116657 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,23,317])
    ⟨p2,p2,p2,p2,p23,p317,True.intro⟩ (by decide +kernel)

theorem p116741 : Nat.Prime 116741 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,13,449])
    ⟨p2,p2,p5,p13,p449,True.intro⟩ (by decide +kernel)

theorem p116803 : Nat.Prime 116803 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,3,7,103])
    ⟨p2,p3,p3,p3,p3,p7,p103,True.intro⟩ (by decide +kernel)

theorem p116819 : Nat.Prime 116819 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,4493])
    ⟨p2,p13,p4493,True.intro⟩ (by decide +kernel)

theorem p116867 : Nat.Prime 116867 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,71,823])
    ⟨p2,p71,p823,True.intro⟩ (by decide +kernel)

theorem p116927 : Nat.Prime 116927 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,17,19,181])
    ⟨p2,p17,p19,p181,True.intro⟩ (by decide +kernel)

theorem p116929 : Nat.Prime 116929 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,2,2,2,3,3,7,29])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p7,p29,True.intro⟩ (by decide +kernel)

theorem p117191 : Nat.Prime 117191 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,11719])
    ⟨p2,p5,p11719,True.intro⟩ (by decide +kernel)

theorem p117307 : Nat.Prime 117307 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,7,7,7,19])
    ⟨p2,p3,p3,p7,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p117329 : Nat.Prime 117329 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7333])
    ⟨p2,p2,p2,p2,p7333,True.intro⟩ (by decide +kernel)

theorem p117541 : Nat.Prime 117541 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,3,5,653])
    ⟨p2,p2,p3,p3,p5,p653,True.intro⟩ (by decide +kernel)

theorem p117779 : Nat.Prime 117779 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,58889])
    ⟨p2,p58889,True.intro⟩ (by decide +kernel)

theorem p118057 : Nat.Prime 118057 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,3,4919])
    ⟨p2,p2,p2,p3,p4919,True.intro⟩ (by decide +kernel)

theorem p118081 : Nat.Prime 118081 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,2,3,3,5,41])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p41,True.intro⟩ (by decide +kernel)

theorem p118127 : Nat.Prime 118127 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,59063])
    ⟨p2,p59063,True.intro⟩ (by decide +kernel)

theorem p118369 : Nat.Prime 118369 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,3,3,3,137])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p137,True.intro⟩ (by decide +kernel)

theorem p118373 : Nat.Prime 118373 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,101,293])
    ⟨p2,p2,p101,p293,True.intro⟩ (by decide +kernel)

theorem p118493 : Nat.Prime 118493 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,11,2693])
    ⟨p2,p2,p11,p2693,True.intro⟩ (by decide +kernel)

theorem p118543 : Nat.Prime 118543 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,23,859])
    ⟨p2,p3,p23,p859,True.intro⟩ (by decide +kernel)

theorem p118621 : Nat.Prime 118621 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,3,5,659])
    ⟨p2,p2,p3,p3,p5,p659,True.intro⟩ (by decide +kernel)

theorem p118673 : Nat.Prime 118673 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7417])
    ⟨p2,p2,p2,p2,p7417,True.intro⟩ (by decide +kernel)

theorem p118709 : Nat.Prime 118709 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,59,503])
    ⟨p2,p2,p59,p503,True.intro⟩ (by decide +kernel)

theorem p118739 : Nat.Prime 118739 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,59369])
    ⟨p2,p59369,True.intro⟩ (by decide +kernel)

theorem p118799 : Nat.Prime 118799 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,59399])
    ⟨p2,p59399,True.intro⟩ (by decide +kernel)

theorem p118913 : Nat.Prime 118913 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,929])
    ⟨p2,p2,p2,p2,p2,p2,p2,p929,True.intro⟩ (by decide +kernel)

theorem p118973 : Nat.Prime 118973 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,7,607])
    ⟨p2,p2,p7,p7,p607,True.intro⟩ (by decide +kernel)

theorem p119099 : Nat.Prime 119099 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,47,181])
    ⟨p2,p7,p47,p181,True.intro⟩ (by decide +kernel)

theorem p119237 : Nat.Prime 119237 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,2293])
    ⟨p2,p2,p13,p2293,True.intro⟩ (by decide +kernel)

theorem p119267 : Nat.Prime 119267 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,7,1217])
    ⟨p2,p7,p7,p1217,True.intro⟩ (by decide +kernel)

theorem p119291 : Nat.Prime 119291 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,79,151])
    ⟨p2,p5,p79,p151,True.intro⟩ (by decide +kernel)

theorem p119503 : Nat.Prime 119503 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,3,2213])
    ⟨p2,p3,p3,p3,p2213,True.intro⟩ (by decide +kernel)

theorem p119633 : Nat.Prime 119633 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7477])
    ⟨p2,p2,p2,p2,p7477,True.intro⟩ (by decide +kernel)

theorem p119653 : Nat.Prime 119653 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,13,13,59])
    ⟨p2,p2,p3,p13,p13,p59,True.intro⟩ (by decide +kernel)

theorem p119773 : Nat.Prime 119773 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,1109])
    ⟨p2,p2,p3,p3,p3,p1109,True.intro⟩ (by decide +kernel)

theorem p119809 : Nat.Prime 119809 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,2,2,2,2,2,2,3,3,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p13,True.intro⟩ (by decide +kernel)

theorem p120199 : Nat.Prime 120199 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,13,23,67])
    ⟨p2,p3,p13,p23,p67,True.intro⟩ (by decide +kernel)

theorem p120209 : Nat.Prime 120209 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,11,683])
    ⟨p2,p2,p2,p2,p11,p683,True.intro⟩ (by decide +kernel)

theorem p120473 : Nat.Prime 120473 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,11,37,37])
    ⟨p2,p2,p2,p11,p37,p37,True.intro⟩ (by decide +kernel)

theorem p120557 : Nat.Prime 120557 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,30139])
    ⟨p2,p2,p30139,True.intro⟩ (by decide +kernel)

theorem p120763 : Nat.Prime 120763 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,6709])
    ⟨p2,p3,p3,p6709,True.intro⟩ (by decide +kernel)

theorem p120871 : Nat.Prime 120871 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,5,17,79])
    ⟨p2,p3,p3,p5,p17,p79,True.intro⟩ (by decide +kernel)

theorem p120907 : Nat.Prime 120907 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,2239])
    ⟨p2,p3,p3,p3,p2239,True.intro⟩ (by decide +kernel)

theorem p120941 : Nat.Prime 120941 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,6047])
    ⟨p2,p2,p5,p6047,True.intro⟩ (by decide +kernel)

theorem p121001 : Nat.Prime 121001 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,5,5,5,11,11])
    ⟨p2,p2,p2,p5,p5,p5,p11,p11,True.intro⟩ (by decide +kernel)

theorem p121007 : Nat.Prime 121007 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,17,3559])
    ⟨p2,p17,p3559,True.intro⟩ (by decide +kernel)

theorem p121013 : Nat.Prime 121013 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,30253])
    ⟨p2,p2,p30253,True.intro⟩ (by decide +kernel)

theorem p121123 : Nat.Prime 121123 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,2243])
    ⟨p2,p3,p3,p3,p2243,True.intro⟩ (by decide +kernel)

theorem p121181 : Nat.Prime 121181 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,73,83])
    ⟨p2,p2,p5,p73,p83,True.intro⟩ (by decide +kernel)

theorem p121229 : Nat.Prime 121229 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,30307])
    ⟨p2,p2,p30307,True.intro⟩ (by decide +kernel)

theorem p121313 : Nat.Prime 121313 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,17,223])
    ⟨p2,p2,p2,p2,p2,p17,p223,True.intro⟩ (by decide +kernel)

theorem p121507 : Nat.Prime 121507 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,11,263])
    ⟨p2,p3,p7,p11,p263,True.intro⟩ (by decide +kernel)

theorem p121547 : Nat.Prime 121547 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,60773])
    ⟨p2,p60773,True.intro⟩ (by decide +kernel)

theorem p121571 : Nat.Prime 121571 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,12157])
    ⟨p2,p5,p12157,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

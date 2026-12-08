import AllSquareTriples
import TripleFullP000
import TripleFullP025
import TripleFullP001
import TripleFullP017
import TripleFullP007
import TripleFullP054
import TripleFullP040
import TripleFullP006
import TripleFullP009
import TripleFullP055
import TripleFullP020
import TripleFullP004
import TripleFullP046
import TripleFullP002
import TripleFullP021
import TripleFullP010
import TripleFullP015
import TripleFullP003
import TripleFullP011
import TripleFullP041
import TripleFullP008
import TripleFullP005
import TripleFullP031
import TripleFullP024
import TripleFullP023
import TripleFullP019
import TripleFullP037
import TripleFullP028
import TripleFullP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p562987 : Nat.Prime 562987 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,31277])
    ⟨p2,p3,p3,p31277,True.intro⟩ (by decide +kernel)

theorem p563119 : Nat.Prime 563119 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,127,739])
    ⟨p2,p3,p127,p739,True.intro⟩ (by decide +kernel)

theorem p563149 : Nat.Prime 563149 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,15643])
    ⟨p2,p2,p3,p3,p15643,True.intro⟩ (by decide +kernel)

theorem p563401 : Nat.Prime 563401 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,3,5,5,313])
    ⟨p2,p2,p2,p3,p3,p5,p5,p313,True.intro⟩ (by decide +kernel)

theorem p564133 : Nat.Prime 564133 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,53,887])
    ⟨p2,p2,p3,p53,p887,True.intro⟩ (by decide +kernel)

theorem p564163 : Nat.Prime 564163 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,17,5531])
    ⟨p2,p3,p17,p5531,True.intro⟩ (by decide +kernel)

theorem p564827 : Nat.Prime 564827 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,282413])
    ⟨p2,p282413,True.intro⟩ (by decide +kernel)

theorem p564899 : Nat.Prime 564899 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,41,83,83])
    ⟨p2,p41,p83,p83,True.intro⟩ (by decide +kernel)

theorem p566107 : Nat.Prime 566107 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,94351])
    ⟨p2,p3,p94351,True.intro⟩ (by decide +kernel)

theorem p566393 : Nat.Prime 566393 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,83,853])
    ⟨p2,p2,p2,p83,p853,True.intro⟩ (by decide +kernel)

theorem p567179 : Nat.Prime 567179 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,61,4649])
    ⟨p2,p61,p4649,True.intro⟩ (by decide +kernel)

theorem p568241 : Nat.Prime 568241 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,5,7103])
    ⟨p2,p2,p2,p2,p5,p7103,True.intro⟩ (by decide +kernel)

theorem p569267 : Nat.Prime 569267 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,284633])
    ⟨p2,p284633,True.intro⟩ (by decide +kernel)

theorem p569717 : Nat.Prime 569717 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,20347])
    ⟨p2,p2,p7,p20347,True.intro⟩ (by decide +kernel)

theorem p570071 : Nat.Prime 570071 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,5,109,523])
    ⟨p2,p5,p109,p523,True.intro⟩ (by decide +kernel)

theorem p570131 : Nat.Prime 570131 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,5,11,71,73])
    ⟨p2,p5,p11,p71,p73,True.intro⟩ (by decide +kernel)

theorem p570191 : Nat.Prime 570191 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,5,19,3001])
    ⟨p2,p5,p19,p3001,True.intro⟩ (by decide +kernel)

theorem p570379 : Nat.Prime 570379 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,95063])
    ⟨p2,p3,p95063,True.intro⟩ (by decide +kernel)

theorem p570733 : Nat.Prime 570733 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,199,239])
    ⟨p2,p2,p3,p199,p239,True.intro⟩ (by decide +kernel)

theorem p571037 : Nat.Prime 571037 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,142759])
    ⟨p2,p2,p142759,True.intro⟩ (by decide +kernel)

theorem p571147 : Nat.Prime 571147 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,95191])
    ⟨p2,p3,p95191,True.intro⟩ (by decide +kernel)

theorem p571777 : Nat.Prime 571777 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,2,2,3,1489])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p1489,True.intro⟩ (by decide +kernel)

theorem p572807 : Nat.Prime 572807 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,13,22031])
    ⟨p2,p13,p22031,True.intro⟩ (by decide +kernel)

theorem p573523 : Nat.Prime 573523 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,61,1567])
    ⟨p2,p3,p61,p1567,True.intro⟩ (by decide +kernel)

theorem p573739 : Nat.Prime 573739 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,11,8693])
    ⟨p2,p3,p11,p8693,True.intro⟩ (by decide +kernel)

theorem p573967 : Nat.Prime 573967 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,3,3,3,3,3,1181])
    ⟨p2,p3,p3,p3,p3,p3,p1181,True.intro⟩ (by decide +kernel)

theorem p574081 : Nat.Prime 574081 :=
  prime_packet (g:=19) (width:=21) (qs:=[2,2,2,2,2,2,2,3,5,13,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p13,p23,True.intro⟩ (by decide +kernel)

theorem p574157 : Nat.Prime 574157 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,11,13049])
    ⟨p2,p2,p11,p13049,True.intro⟩ (by decide +kernel)

theorem p574439 : Nat.Prime 574439 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,287219])
    ⟨p2,p287219,True.intro⟩ (by decide +kernel)

theorem p574657 : Nat.Prime 574657 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,2,3,41,73])
    ⟨p2,p2,p2,p2,p2,p2,p3,p41,p73,True.intro⟩ (by decide +kernel)

theorem p575203 : Nat.Prime 575203 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,3,37,2591])
    ⟨p2,p3,p37,p2591,True.intro⟩ (by decide +kernel)

theorem p575473 : Nat.Prime 575473 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,3,19,631])
    ⟨p2,p2,p2,p2,p3,p19,p631,True.intro⟩ (by decide +kernel)

theorem p576167 : Nat.Prime 576167 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,31,9293])
    ⟨p2,p31,p9293,True.intro⟩ (by decide +kernel)

theorem p577069 : Nat.Prime 577069 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,19,2531])
    ⟨p2,p2,p3,p19,p2531,True.intro⟩ (by decide +kernel)

theorem p577589 : Nat.Prime 577589 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,11,13127])
    ⟨p2,p2,p11,p13127,True.intro⟩ (by decide +kernel)

theorem p578327 : Nat.Prime 578327 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,7,101,409])
    ⟨p2,p7,p101,p409,True.intro⟩ (by decide +kernel)

theorem p578689 : Nat.Prime 578689 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,2,2,2,2,2,2,3,11,137])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p11,p137,True.intro⟩ (by decide +kernel)

theorem p580001 : Nat.Prime 580001 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,5,5,5,5,29])
    ⟨p2,p2,p2,p2,p2,p5,p5,p5,p5,p29,True.intro⟩ (by decide +kernel)

theorem p580183 : Nat.Prime 580183 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,96697])
    ⟨p2,p3,p96697,True.intro⟩ (by decide +kernel)

theorem p580513 : Nat.Prime 580513 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,2,2,3,6047])
    ⟨p2,p2,p2,p2,p2,p3,p6047,True.intro⟩ (by decide +kernel)

theorem p580871 : Nat.Prime 580871 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,29,2003])
    ⟨p2,p5,p29,p2003,True.intro⟩ (by decide +kernel)

theorem p580889 : Nat.Prime 580889 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,7,11,23,41])
    ⟨p2,p2,p2,p7,p11,p23,p41,True.intro⟩ (by decide +kernel)

theorem p581551 : Nat.Prime 581551 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,5,3877])
    ⟨p2,p3,p5,p5,p3877,True.intro⟩ (by decide +kernel)

theorem p581699 : Nat.Prime 581699 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,13,13,1721])
    ⟨p2,p13,p13,p1721,True.intro⟩ (by decide +kernel)

theorem p582433 : Nat.Prime 582433 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,6067])
    ⟨p2,p2,p2,p2,p2,p3,p6067,True.intro⟩ (by decide +kernel)

theorem p583603 : Nat.Prime 583603 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,23,4229])
    ⟨p2,p3,p23,p4229,True.intro⟩ (by decide +kernel)

theorem p583789 : Nat.Prime 583789 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,48649])
    ⟨p2,p2,p3,p48649,True.intro⟩ (by decide +kernel)

theorem p584141 : Nat.Prime 584141 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,5,29207])
    ⟨p2,p2,p5,p29207,True.intro⟩ (by decide +kernel)

theorem p585619 : Nat.Prime 585619 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,11,19,467])
    ⟨p2,p3,p11,p19,p467,True.intro⟩ (by decide +kernel)

theorem p587269 : Nat.Prime 587269 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,11,1483])
    ⟨p2,p2,p3,p3,p11,p1483,True.intro⟩ (by decide +kernel)

theorem p587381 : Nat.Prime 587381 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,43,683])
    ⟨p2,p2,p5,p43,p683,True.intro⟩ (by decide +kernel)

theorem p587621 : Nat.Prime 587621 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,5,11,2671])
    ⟨p2,p2,p5,p11,p2671,True.intro⟩ (by decide +kernel)

theorem p587887 : Nat.Prime 587887 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,13,7537])
    ⟨p2,p3,p13,p7537,True.intro⟩ (by decide +kernel)

theorem p588083 : Nat.Prime 588083 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,11,26731])
    ⟨p2,p11,p26731,True.intro⟩ (by decide +kernel)

theorem p589759 : Nat.Prime 589759 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,13,7561])
    ⟨p2,p3,p13,p7561,True.intro⟩ (by decide +kernel)

theorem p590431 : Nat.Prime 590431 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,3,5,19681])
    ⟨p2,p3,p5,p19681,True.intro⟩ (by decide +kernel)

theorem p590627 : Nat.Prime 590627 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,295313])
    ⟨p2,p295313,True.intro⟩ (by decide +kernel)

theorem p591581 : Nat.Prime 591581 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,11,2689])
    ⟨p2,p2,p5,p11,p2689,True.intro⟩ (by decide +kernel)

theorem p591673 : Nat.Prime 591673 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,89,277])
    ⟨p2,p2,p2,p3,p89,p277,True.intro⟩ (by decide +kernel)

theorem p592139 : Nat.Prime 592139 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,107,2767])
    ⟨p2,p107,p2767,True.intro⟩ (by decide +kernel)

theorem p592351 : Nat.Prime 592351 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,5,11,359])
    ⟨p2,p3,p5,p5,p11,p359,True.intro⟩ (by decide +kernel)

theorem p593143 : Nat.Prime 593143 :=
  prime_packet (g:=31) (width:=21) (qs:=[2,3,11,11,19,43])
    ⟨p2,p3,p11,p11,p19,p43,True.intro⟩ (by decide +kernel)

theorem p593587 : Nat.Prime 593587 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,7,7,673])
    ⟨p2,p3,p3,p7,p7,p673,True.intro⟩ (by decide +kernel)

theorem p594179 : Nat.Prime 594179 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,13,22853])
    ⟨p2,p13,p22853,True.intro⟩ (by decide +kernel)

theorem p594749 : Nat.Prime 594749 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,11,1931])
    ⟨p2,p2,p7,p11,p1931,True.intro⟩ (by decide +kernel)

theorem p594773 : Nat.Prime 594773 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,148693])
    ⟨p2,p2,p148693,True.intro⟩ (by decide +kernel)

theorem p594929 : Nat.Prime 594929 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,19,19,103])
    ⟨p2,p2,p2,p2,p19,p19,p103,True.intro⟩ (by decide +kernel)

theorem p595523 : Nat.Prime 595523 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,167,1783])
    ⟨p2,p167,p1783,True.intro⟩ (by decide +kernel)

theorem p596879 : Nat.Prime 596879 :=
  prime_packet (g:=23) (width:=21) (qs:=[2,29,41,251])
    ⟨p2,p29,p41,p251,True.intro⟩ (by decide +kernel)

theorem p597209 : Nat.Prime 597209 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,19,3929])
    ⟨p2,p2,p2,p19,p3929,True.intro⟩ (by decide +kernel)

theorem p597239 : Nat.Prime 597239 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,67,4457])
    ⟨p2,p67,p4457,True.intro⟩ (by decide +kernel)

theorem p597407 : Nat.Prime 597407 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,281,1063])
    ⟨p2,p281,p1063,True.intro⟩ (by decide +kernel)

theorem p597577 : Nat.Prime 597577 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,7,3557])
    ⟨p2,p2,p2,p3,p7,p3557,True.intro⟩ (by decide +kernel)

theorem p597593 : Nat.Prime 597593 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,74699])
    ⟨p2,p2,p2,p74699,True.intro⟩ (by decide +kernel)

theorem p599701 : Nat.Prime 599701 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,5,5,1999])
    ⟨p2,p2,p3,p5,p5,p1999,True.intro⟩ (by decide +kernel)

theorem p601607 : Nat.Prime 601607 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,233,1291])
    ⟨p2,p233,p1291,True.intro⟩ (by decide +kernel)

theorem p602513 : Nat.Prime 602513 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,37657])
    ⟨p2,p2,p2,p2,p37657,True.intro⟩ (by decide +kernel)

theorem p602717 : Nat.Prime 602717 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,53,2843])
    ⟨p2,p2,p53,p2843,True.intro⟩ (by decide +kernel)

theorem p603131 : Nat.Prime 603131 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,11,5483])
    ⟨p2,p5,p11,p5483,True.intro⟩ (by decide +kernel)

theorem p603563 : Nat.Prime 603563 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,307,983])
    ⟨p2,p307,p983,True.intro⟩ (by decide +kernel)

theorem p604397 : Nat.Prime 604397 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,13,59,197])
    ⟨p2,p2,p13,p59,p197,True.intro⟩ (by decide +kernel)

theorem p604711 : Nat.Prime 604711 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,5,6719])
    ⟨p2,p3,p3,p5,p6719,True.intro⟩ (by decide +kernel)

theorem p605471 : Nat.Prime 605471 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,5,191,317])
    ⟨p2,p5,p191,p317,True.intro⟩ (by decide +kernel)

theorem p606833 : Nat.Prime 606833 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,17,23,97])
    ⟨p2,p2,p2,p2,p17,p23,p97,True.intro⟩ (by decide +kernel)

theorem p606961 : Nat.Prime 606961 :=
  prime_packet (g:=23) (width:=21) (qs:=[2,2,2,2,3,3,3,5,281])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p281,True.intro⟩ (by decide +kernel)

theorem p608269 : Nat.Prime 608269 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,173,293])
    ⟨p2,p2,p3,p173,p293,True.intro⟩ (by decide +kernel)

theorem p608851 : Nat.Prime 608851 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,3,3,3,5,5,11,41])
    ⟨p2,p3,p3,p3,p5,p5,p11,p41,True.intro⟩ (by decide +kernel)

theorem p608903 : Nat.Prime 608903 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,7,23,31,61])
    ⟨p2,p7,p23,p31,p61,True.intro⟩ (by decide +kernel)

theorem p609307 : Nat.Prime 609307 :=
  prime_packet (g:=14) (width:=21) (qs:=[2,3,173,587])
    ⟨p2,p3,p173,p587,True.intro⟩ (by decide +kernel)

theorem p610163 : Nat.Prime 610163 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,41,1063])
    ⟨p2,p7,p41,p1063,True.intro⟩ (by decide +kernel)

theorem p611879 : Nat.Prime 611879 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,31,71,139])
    ⟨p2,p31,p71,p139,True.intro⟩ (by decide +kernel)

theorem p612011 : Nat.Prime 612011 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,5,7,7,1249])
    ⟨p2,p5,p7,p7,p1249,True.intro⟩ (by decide +kernel)

theorem p612613 : Nat.Prime 612613 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,7,11,13,17])
    ⟨p2,p2,p3,p3,p7,p11,p13,p17,True.intro⟩ (by decide +kernel)

theorem p612719 : Nat.Prime 612719 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,306359])
    ⟨p2,p306359,True.intro⟩ (by decide +kernel)

theorem p612737 : Nat.Prime 612737 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,4787])
    ⟨p2,p2,p2,p2,p2,p2,p2,p4787,True.intro⟩ (by decide +kernel)

theorem p613451 : Nat.Prime 613451 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,5,12269])
    ⟨p2,p5,p5,p12269,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

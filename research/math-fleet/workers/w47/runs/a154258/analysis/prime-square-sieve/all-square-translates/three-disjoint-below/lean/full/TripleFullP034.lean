import AllSquareTriples
import TripleFullP000
import TripleFullP005
import TripleFullP006
import TripleFullP003
import TripleFullP001
import TripleFullP024
import TripleFullP007
import TripleFullP016
import TripleFullP012
import TripleFullP002
import TripleFullP004
import TripleFullP025
import TripleFullP008
import TripleFullP017
import TripleFullP010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p57947 : Nat.Prime 57947 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,4139])
    ⟨p2,p7,p4139,True.intro⟩ (by decide +kernel)

theorem p57973 : Nat.Prime 57973 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,4831])
    ⟨p2,p2,p3,p4831,True.intro⟩ (by decide +kernel)

theorem p57991 : Nat.Prime 57991 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,5,1933])
    ⟨p2,p3,p5,p1933,True.intro⟩ (by decide +kernel)

theorem p58027 : Nat.Prime 58027 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,19,509])
    ⟨p2,p3,p19,p509,True.intro⟩ (by decide +kernel)

theorem p58043 : Nat.Prime 58043 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,29021])
    ⟨p2,p29021,True.intro⟩ (by decide +kernel)

theorem p58067 : Nat.Prime 58067 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,29033])
    ⟨p2,p29033,True.intro⟩ (by decide +kernel)

theorem p58171 : Nat.Prime 58171 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,7,277])
    ⟨p2,p3,p5,p7,p277,True.intro⟩ (by decide +kernel)

theorem p58207 : Nat.Prime 58207 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,89,109])
    ⟨p2,p3,p89,p109,True.intro⟩ (by decide +kernel)

theorem p58211 : Nat.Prime 58211 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5821])
    ⟨p2,p5,p5821,True.intro⟩ (by decide +kernel)

theorem p58229 : Nat.Prime 58229 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,14557])
    ⟨p2,p2,p14557,True.intro⟩ (by decide +kernel)

theorem p58231 : Nat.Prime 58231 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,5,647])
    ⟨p2,p3,p3,p5,p647,True.intro⟩ (by decide +kernel)

theorem p58237 : Nat.Prime 58237 :=
  prime_packet (g:=15) (width:=17) (qs:=[2,2,3,23,211])
    ⟨p2,p2,p3,p23,p211,True.intro⟩ (by decide +kernel)

theorem p58243 : Nat.Prime 58243 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,17,571])
    ⟨p2,p3,p17,p571,True.intro⟩ (by decide +kernel)

theorem p58313 : Nat.Prime 58313 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,37,197])
    ⟨p2,p2,p2,p37,p197,True.intro⟩ (by decide +kernel)

theorem p58363 : Nat.Prime 58363 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,71,137])
    ⟨p2,p3,p71,p137,True.intro⟩ (by decide +kernel)

theorem p58379 : Nat.Prime 58379 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,17,17,101])
    ⟨p2,p17,p17,p101,True.intro⟩ (by decide +kernel)

theorem p58411 : Nat.Prime 58411 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,5,11,59])
    ⟨p2,p3,p3,p5,p11,p59,True.intro⟩ (by decide +kernel)

theorem p58477 : Nat.Prime 58477 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,11,443])
    ⟨p2,p2,p3,p11,p443,True.intro⟩ (by decide +kernel)

theorem p58543 : Nat.Prime 58543 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,11,887])
    ⟨p2,p3,p11,p887,True.intro⟩ (by decide +kernel)

theorem p58603 : Nat.Prime 58603 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,9767])
    ⟨p2,p3,p9767,True.intro⟩ (by decide +kernel)

theorem p58631 : Nat.Prime 58631 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,5,11,13,41])
    ⟨p2,p5,p11,p13,p41,True.intro⟩ (by decide +kernel)

theorem p58889 : Nat.Prime 58889 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,17,433])
    ⟨p2,p2,p2,p17,p433,True.intro⟩ (by decide +kernel)

theorem p58963 : Nat.Prime 58963 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,31,317])
    ⟨p2,p3,p31,p317,True.intro⟩ (by decide +kernel)

theorem p59063 : Nat.Prime 59063 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,29531])
    ⟨p2,p29531,True.intro⟩ (by decide +kernel)

theorem p59083 : Nat.Prime 59083 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,43,229])
    ⟨p2,p3,p43,p229,True.intro⟩ (by decide +kernel)

theorem p59219 : Nat.Prime 59219 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,29,1021])
    ⟨p2,p29,p1021,True.intro⟩ (by decide +kernel)

theorem p59221 : Nat.Prime 59221 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,5,7,47])
    ⟨p2,p2,p3,p3,p5,p7,p47,True.intro⟩ (by decide +kernel)

theorem p59357 : Nat.Prime 59357 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,19,71])
    ⟨p2,p2,p11,p19,p71,True.intro⟩ (by decide +kernel)

theorem p59359 : Nat.Prime 59359 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,13,761])
    ⟨p2,p3,p13,p761,True.intro⟩ (by decide +kernel)

theorem p59369 : Nat.Prime 59369 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,41,181])
    ⟨p2,p2,p2,p41,p181,True.intro⟩ (by decide +kernel)

theorem p59399 : Nat.Prime 59399 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,17,1747])
    ⟨p2,p17,p1747,True.intro⟩ (by decide +kernel)

theorem p59407 : Nat.Prime 59407 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,9901])
    ⟨p2,p3,p9901,True.intro⟩ (by decide +kernel)

theorem p59441 : Nat.Prime 59441 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,5,743])
    ⟨p2,p2,p2,p2,p5,p743,True.intro⟩ (by decide +kernel)

theorem p59671 : Nat.Prime 59671 :=
  prime_packet (g:=12) (width:=17) (qs:=[2,3,3,3,5,13,17])
    ⟨p2,p3,p3,p3,p5,p13,p17,True.intro⟩ (by decide +kernel)

theorem p59743 : Nat.Prime 59743 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3319])
    ⟨p2,p3,p3,p3319,True.intro⟩ (by decide +kernel)

theorem p59753 : Nat.Prime 59753 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,7,11,97])
    ⟨p2,p2,p2,p7,p11,p97,True.intro⟩ (by decide +kernel)

theorem p59797 : Nat.Prime 59797 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,11,151])
    ⟨p2,p2,p3,p3,p11,p151,True.intro⟩ (by decide +kernel)

theorem p59999 : Nat.Prime 59999 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,131,229])
    ⟨p2,p131,p229,True.intro⟩ (by decide +kernel)

theorem p60029 : Nat.Prime 60029 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,43,349])
    ⟨p2,p2,p43,p349,True.intro⟩ (by decide +kernel)

theorem p60083 : Nat.Prime 60083 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,2731])
    ⟨p2,p11,p2731,True.intro⟩ (by decide +kernel)

theorem p60103 : Nat.Prime 60103 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,3,3,7,53])
    ⟨p2,p3,p3,p3,p3,p7,p53,True.intro⟩ (by decide +kernel)

theorem p60223 : Nat.Prime 60223 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10037])
    ⟨p2,p3,p10037,True.intro⟩ (by decide +kernel)

theorem p60289 : Nat.Prime 60289 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,2,2,3,157])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p157,True.intro⟩ (by decide +kernel)

theorem p60331 : Nat.Prime 60331 :=
  prime_packet (g:=12) (width:=17) (qs:=[2,3,5,2011])
    ⟨p2,p3,p5,p2011,True.intro⟩ (by decide +kernel)

theorem p60383 : Nat.Prime 60383 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,19,227])
    ⟨p2,p7,p19,p227,True.intro⟩ (by decide +kernel)

theorem p60521 : Nat.Prime 60521 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,17,89])
    ⟨p2,p2,p2,p5,p17,p89,True.intro⟩ (by decide +kernel)

theorem p60539 : Nat.Prime 60539 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,30269])
    ⟨p2,p30269,True.intro⟩ (by decide +kernel)

theorem p60607 : Nat.Prime 60607 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,7,13,37])
    ⟨p2,p3,p3,p7,p13,p37,True.intro⟩ (by decide +kernel)

theorem p60611 : Nat.Prime 60611 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,5,11,19,29])
    ⟨p2,p5,p11,p19,p29,True.intro⟩ (by decide +kernel)

theorem p60703 : Nat.Prime 60703 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,67,151])
    ⟨p2,p3,p67,p151,True.intro⟩ (by decide +kernel)

theorem p60737 : Nat.Prime 60737 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,13,73])
    ⟨p2,p2,p2,p2,p2,p2,p13,p73,True.intro⟩ (by decide +kernel)

theorem p60761 : Nat.Prime 60761 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,2,5,7,7,31])
    ⟨p2,p2,p2,p5,p7,p7,p31,True.intro⟩ (by decide +kernel)

theorem p60773 : Nat.Prime 60773 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,15193])
    ⟨p2,p2,p15193,True.intro⟩ (by decide +kernel)

theorem p60779 : Nat.Prime 60779 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,30389])
    ⟨p2,p30389,True.intro⟩ (by decide +kernel)

theorem p60811 : Nat.Prime 60811 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,2027])
    ⟨p2,p3,p5,p2027,True.intro⟩ (by decide +kernel)

theorem p60899 : Nat.Prime 60899 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,30449])
    ⟨p2,p30449,True.intro⟩ (by decide +kernel)

theorem p60923 : Nat.Prime 60923 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,83,367])
    ⟨p2,p83,p367,True.intro⟩ (by decide +kernel)

theorem p60953 : Nat.Prime 60953 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,19,401])
    ⟨p2,p2,p2,p19,p401,True.intro⟩ (by decide +kernel)

theorem p60961 : Nat.Prime 60961 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,3,5,127])
    ⟨p2,p2,p2,p2,p2,p3,p5,p127,True.intro⟩ (by decide +kernel)

theorem p61169 : Nat.Prime 61169 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,3823])
    ⟨p2,p2,p2,p2,p3823,True.intro⟩ (by decide +kernel)

theorem p61261 : Nat.Prime 61261 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,1021])
    ⟨p2,p2,p3,p5,p1021,True.intro⟩ (by decide +kernel)

theorem p61291 : Nat.Prime 61291 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,5,227])
    ⟨p2,p3,p3,p3,p5,p227,True.intro⟩ (by decide +kernel)

theorem p61379 : Nat.Prime 61379 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,30689])
    ⟨p2,p30689,True.intro⟩ (by decide +kernel)

theorem p61547 : Nat.Prime 61547 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,30773])
    ⟨p2,p30773,True.intro⟩ (by decide +kernel)

theorem p61559 : Nat.Prime 61559 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,4397])
    ⟨p2,p7,p4397,True.intro⟩ (by decide +kernel)

theorem p61613 : Nat.Prime 61613 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,73,211])
    ⟨p2,p2,p73,p211,True.intro⟩ (by decide +kernel)

theorem p61631 : Nat.Prime 61631 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,6163])
    ⟨p2,p5,p6163,True.intro⟩ (by decide +kernel)

theorem p61717 : Nat.Prime 61717 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,37,139])
    ⟨p2,p2,p3,p37,p139,True.intro⟩ (by decide +kernel)

theorem p61729 : Nat.Prime 61729 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,3,643])
    ⟨p2,p2,p2,p2,p2,p3,p643,True.intro⟩ (by decide +kernel)

theorem p61813 : Nat.Prime 61813 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,17,101])
    ⟨p2,p2,p3,p3,p17,p101,True.intro⟩ (by decide +kernel)

theorem p61819 : Nat.Prime 61819 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10303])
    ⟨p2,p3,p10303,True.intro⟩ (by decide +kernel)

theorem p61981 : Nat.Prime 61981 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,3,5,1033])
    ⟨p2,p2,p3,p5,p1033,True.intro⟩ (by decide +kernel)

theorem p62017 : Nat.Prime 62017 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,2,2,3,17,19])
    ⟨p2,p2,p2,p2,p2,p2,p3,p17,p19,True.intro⟩ (by decide +kernel)

theorem p62071 : Nat.Prime 62071 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,5,2069])
    ⟨p2,p3,p5,p2069,True.intro⟩ (by decide +kernel)

theorem p62081 : Nat.Prime 62081 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,2,2,2,2,2,5,97])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p97,True.intro⟩ (by decide +kernel)

theorem p62119 : Nat.Prime 62119 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,3,7,17,29])
    ⟨p2,p3,p3,p7,p17,p29,True.intro⟩ (by decide +kernel)

theorem p62131 : Nat.Prime 62131 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,19,109])
    ⟨p2,p3,p5,p19,p109,True.intro⟩ (by decide +kernel)

theorem p62171 : Nat.Prime 62171 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,6217])
    ⟨p2,p5,p6217,True.intro⟩ (by decide +kernel)

theorem p62189 : Nat.Prime 62189 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,2221])
    ⟨p2,p2,p7,p2221,True.intro⟩ (by decide +kernel)

theorem p62219 : Nat.Prime 62219 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,13,2393])
    ⟨p2,p13,p2393,True.intro⟩ (by decide +kernel)

theorem p62233 : Nat.Prime 62233 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,2593])
    ⟨p2,p2,p2,p3,p2593,True.intro⟩ (by decide +kernel)

theorem p62273 : Nat.Prime 62273 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,7,139])
    ⟨p2,p2,p2,p2,p2,p2,p7,p139,True.intro⟩ (by decide +kernel)

theorem p62299 : Nat.Prime 62299 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3461])
    ⟨p2,p3,p3,p3461,True.intro⟩ (by decide +kernel)

theorem p62347 : Nat.Prime 62347 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10391])
    ⟨p2,p3,p10391,True.intro⟩ (by decide +kernel)

theorem p62401 : Nat.Prime 62401 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,2,2,2,3,5,5,13])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p62423 : Nat.Prime 62423 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,23,23,59])
    ⟨p2,p23,p23,p59,True.intro⟩ (by decide +kernel)

theorem p62459 : Nat.Prime 62459 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,11,17,167])
    ⟨p2,p11,p17,p167,True.intro⟩ (by decide +kernel)

theorem p62467 : Nat.Prime 62467 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,29,359])
    ⟨p2,p3,p29,p359,True.intro⟩ (by decide +kernel)

theorem p62497 : Nat.Prime 62497 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,2,3,3,7,31])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p31,True.intro⟩ (by decide +kernel)

theorem p62591 : Nat.Prime 62591 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,11,569])
    ⟨p2,p5,p11,p569,True.intro⟩ (by decide +kernel)

theorem p62597 : Nat.Prime 62597 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,15649])
    ⟨p2,p2,p15649,True.intro⟩ (by decide +kernel)

theorem p62633 : Nat.Prime 62633 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,7829])
    ⟨p2,p2,p2,p7829,True.intro⟩ (by decide +kernel)

theorem p62659 : Nat.Prime 62659 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,59,59])
    ⟨p2,p3,p3,p59,p59,True.intro⟩ (by decide +kernel)

theorem p62687 : Nat.Prime 62687 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,13,2411])
    ⟨p2,p13,p2411,True.intro⟩ (by decide +kernel)

theorem p62723 : Nat.Prime 62723 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,2851])
    ⟨p2,p11,p2851,True.intro⟩ (by decide +kernel)

theorem p62743 : Nat.Prime 62743 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,10457])
    ⟨p2,p3,p10457,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

import AllSquareTriples
import TripleFullP000
import TripleFullP015
import TripleFullP007
import TripleFullP002
import TripleFullP001
import TripleFullP009
import TripleFullP003
import TripleFullP011
import TripleFullP024
import TripleFullP006
import TripleFullP004
import TripleFullP005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p54269 : Nat.Prime 54269 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13567])
    ⟨p2,p2,p13567,True.intro⟩ (by decide +kernel)

theorem p54311 : Nat.Prime 54311 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,5431])
    ⟨p2,p5,p5431,True.intro⟩ (by decide +kernel)

theorem p54331 : Nat.Prime 54331 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,1811])
    ⟨p2,p3,p5,p1811,True.intro⟩ (by decide +kernel)

theorem p54401 : Nat.Prime 54401 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,5,5,17])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p17,True.intro⟩ (by decide +kernel)

theorem p54421 : Nat.Prime 54421 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,907])
    ⟨p2,p2,p3,p5,p907,True.intro⟩ (by decide +kernel)

theorem p54443 : Nat.Prime 54443 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,163,167])
    ⟨p2,p163,p167,True.intro⟩ (by decide +kernel)

theorem p54469 : Nat.Prime 54469 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,17,89])
    ⟨p2,p2,p3,p3,p17,p89,True.intro⟩ (by decide +kernel)

theorem p54503 : Nat.Prime 54503 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,17,229])
    ⟨p2,p7,p17,p229,True.intro⟩ (by decide +kernel)

theorem p54517 : Nat.Prime 54517 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,7,11,59])
    ⟨p2,p2,p3,p7,p11,p59,True.intro⟩ (by decide +kernel)

theorem p54539 : Nat.Prime 54539 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,37,67])
    ⟨p2,p11,p37,p67,True.intro⟩ (by decide +kernel)

theorem p54541 : Nat.Prime 54541 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,3,5,101])
    ⟨p2,p2,p3,p3,p3,p5,p101,True.intro⟩ (by decide +kernel)

theorem p54617 : Nat.Prime 54617 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,6827])
    ⟨p2,p2,p2,p6827,True.intro⟩ (by decide +kernel)

theorem p54629 : Nat.Prime 54629 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,7,1951])
    ⟨p2,p2,p7,p1951,True.intro⟩ (by decide +kernel)

theorem p54631 : Nat.Prime 54631 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,5,607])
    ⟨p2,p3,p3,p5,p607,True.intro⟩ (by decide +kernel)

theorem p54709 : Nat.Prime 54709 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,47,97])
    ⟨p2,p2,p3,p47,p97,True.intro⟩ (by decide +kernel)

theorem p54787 : Nat.Prime 54787 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,23,397])
    ⟨p2,p3,p23,p397,True.intro⟩ (by decide +kernel)

theorem p54869 : Nat.Prime 54869 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,29,43])
    ⟨p2,p2,p11,p29,p43,True.intro⟩ (by decide +kernel)

theorem p54907 : Nat.Prime 54907 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,9151])
    ⟨p2,p3,p9151,True.intro⟩ (by decide +kernel)

theorem p54919 : Nat.Prime 54919 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,3,3,113])
    ⟨p2,p3,p3,p3,p3,p3,p113,True.intro⟩ (by decide +kernel)

theorem p54949 : Nat.Prime 54949 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,19,241])
    ⟨p2,p2,p3,p19,p241,True.intro⟩ (by decide +kernel)

theorem p54983 : Nat.Prime 54983 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,37,743])
    ⟨p2,p37,p743,True.intro⟩ (by decide +kernel)

theorem p55117 : Nat.Prime 55117 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,1531])
    ⟨p2,p2,p3,p3,p1531,True.intro⟩ (by decide +kernel)

theorem p55127 : Nat.Prime 55127 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,43,641])
    ⟨p2,p43,p641,True.intro⟩ (by decide +kernel)

theorem p55163 : Nat.Prime 55163 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,27581])
    ⟨p2,p27581,True.intro⟩ (by decide +kernel)

theorem p55171 : Nat.Prime 55171 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,3,3,5,613])
    ⟨p2,p3,p3,p5,p613,True.intro⟩ (by decide +kernel)

theorem p55217 : Nat.Prime 55217 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,7,17,29])
    ⟨p2,p2,p2,p2,p7,p17,p29,True.intro⟩ (by decide +kernel)

theorem p55249 : Nat.Prime 55249 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,1151])
    ⟨p2,p2,p2,p2,p3,p1151,True.intro⟩ (by decide +kernel)

theorem p55333 : Nat.Prime 55333 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,3,29,53])
    ⟨p2,p2,p3,p3,p29,p53,True.intro⟩ (by decide +kernel)

theorem p55337 : Nat.Prime 55337 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,6917])
    ⟨p2,p2,p2,p6917,True.intro⟩ (by decide +kernel)

theorem p55339 : Nat.Prime 55339 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,23,401])
    ⟨p2,p3,p23,p401,True.intro⟩ (by decide +kernel)

theorem p55351 : Nat.Prime 55351 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,3,3,5,5,41])
    ⟨p2,p3,p3,p3,p5,p5,p41,True.intro⟩ (by decide +kernel)

theorem p55441 : Nat.Prime 55441 :=
  prime_packet (g:=38) (width:=17) (qs:=[2,2,2,2,3,3,5,7,11])
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p55469 : Nat.Prime 55469 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,7,283])
    ⟨p2,p2,p7,p7,p283,True.intro⟩ (by decide +kernel)

theorem p55529 : Nat.Prime 55529 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,11,631])
    ⟨p2,p2,p2,p11,p631,True.intro⟩ (by decide +kernel)

theorem p55547 : Nat.Prime 55547 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,27773])
    ⟨p2,p27773,True.intro⟩ (by decide +kernel)

theorem p55589 : Nat.Prime 55589 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13,1069])
    ⟨p2,p2,p13,p1069,True.intro⟩ (by decide +kernel)

theorem p55631 : Nat.Prime 55631 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,5563])
    ⟨p2,p5,p5563,True.intro⟩ (by decide +kernel)

theorem p55633 : Nat.Prime 55633 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,3,19,61])
    ⟨p2,p2,p2,p2,p3,p19,p61,True.intro⟩ (by decide +kernel)

theorem p55639 : Nat.Prime 55639 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,11,281])
    ⟨p2,p3,p3,p11,p281,True.intro⟩ (by decide +kernel)

theorem p55681 : Nat.Prime 55681 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,2,2,2,3,5,29])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p29,True.intro⟩ (by decide +kernel)

theorem p55691 : Nat.Prime 55691 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5569])
    ⟨p2,p5,p5569,True.intro⟩ (by decide +kernel)

theorem p55721 : Nat.Prime 55721 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,7,199])
    ⟨p2,p2,p2,p5,p7,p199,True.intro⟩ (by decide +kernel)

theorem p55829 : Nat.Prime 55829 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,17,821])
    ⟨p2,p2,p17,p821,True.intro⟩ (by decide +kernel)

theorem p55843 : Nat.Prime 55843 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,41,227])
    ⟨p2,p3,p41,p227,True.intro⟩ (by decide +kernel)

theorem p55849 : Nat.Prime 55849 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,2,3,13,179])
    ⟨p2,p2,p2,p3,p13,p179,True.intro⟩ (by decide +kernel)

theorem p55871 : Nat.Prime 55871 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,37,151])
    ⟨p2,p5,p37,p151,True.intro⟩ (by decide +kernel)

theorem p55897 : Nat.Prime 55897 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,17,137])
    ⟨p2,p2,p2,p3,p17,p137,True.intro⟩ (by decide +kernel)

theorem p55901 : Nat.Prime 55901 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,5,13,43])
    ⟨p2,p2,p5,p5,p13,p43,True.intro⟩ (by decide +kernel)

theorem p55921 : Nat.Prime 55921 :=
  prime_packet (g:=21) (width:=17) (qs:=[2,2,2,2,3,5,233])
    ⟨p2,p2,p2,p2,p3,p5,p233,True.intro⟩ (by decide +kernel)

theorem p55949 : Nat.Prime 55949 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,71,197])
    ⟨p2,p2,p71,p197,True.intro⟩ (by decide +kernel)

theorem p55987 : Nat.Prime 55987 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,31,43])
    ⟨p2,p3,p7,p31,p43,True.intro⟩ (by decide +kernel)

theorem p56039 : Nat.Prime 56039 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,28019])
    ⟨p2,p28019,True.intro⟩ (by decide +kernel)

theorem p56207 : Nat.Prime 56207 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,157,179])
    ⟨p2,p157,p179,True.intro⟩ (by decide +kernel)

theorem p56239 : Nat.Prime 56239 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,13,103])
    ⟨p2,p3,p7,p13,p103,True.intro⟩ (by decide +kernel)

theorem p56249 : Nat.Prime 56249 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,79,89])
    ⟨p2,p2,p2,p79,p89,True.intro⟩ (by decide +kernel)

theorem p56383 : Nat.Prime 56383 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,9397])
    ⟨p2,p3,p9397,True.intro⟩ (by decide +kernel)

theorem p56431 : Nat.Prime 56431 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,5,11,19])
    ⟨p2,p3,p3,p3,p5,p11,p19,True.intro⟩ (by decide +kernel)

theorem p56437 : Nat.Prime 56437 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,4703])
    ⟨p2,p2,p3,p4703,True.intro⟩ (by decide +kernel)

theorem p56443 : Nat.Prime 56443 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,23,409])
    ⟨p2,p3,p23,p409,True.intro⟩ (by decide +kernel)

theorem p56473 : Nat.Prime 56473 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,13,181])
    ⟨p2,p2,p2,p3,p13,p181,True.intro⟩ (by decide +kernel)

theorem p56503 : Nat.Prime 56503 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,43,73])
    ⟨p2,p3,p3,p43,p73,True.intro⟩ (by decide +kernel)

theorem p56519 : Nat.Prime 56519 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,7,11,367])
    ⟨p2,p7,p11,p367,True.intro⟩ (by decide +kernel)

theorem p56527 : Nat.Prime 56527 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,9421])
    ⟨p2,p3,p9421,True.intro⟩ (by decide +kernel)

theorem p56531 : Nat.Prime 56531 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5653])
    ⟨p2,p5,p5653,True.intro⟩ (by decide +kernel)

theorem p56597 : Nat.Prime 56597 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,14149])
    ⟨p2,p2,p14149,True.intro⟩ (by decide +kernel)

theorem p56659 : Nat.Prime 56659 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,19,71])
    ⟨p2,p3,p7,p19,p71,True.intro⟩ (by decide +kernel)

theorem p56681 : Nat.Prime 56681 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,13,109])
    ⟨p2,p2,p2,p5,p13,p109,True.intro⟩ (by decide +kernel)

theorem p56731 : Nat.Prime 56731 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,31,61])
    ⟨p2,p3,p5,p31,p61,True.intro⟩ (by decide +kernel)

theorem p56747 : Nat.Prime 56747 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,17,1669])
    ⟨p2,p17,p1669,True.intro⟩ (by decide +kernel)

theorem p56783 : Nat.Prime 56783 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,29,89])
    ⟨p2,p11,p29,p89,True.intro⟩ (by decide +kernel)

theorem p56813 : Nat.Prime 56813 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,7,2029])
    ⟨p2,p2,p7,p2029,True.intro⟩ (by decide +kernel)

theorem p56821 : Nat.Prime 56821 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,5,947])
    ⟨p2,p2,p3,p5,p947,True.intro⟩ (by decide +kernel)

theorem p56909 : Nat.Prime 56909 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,41,347])
    ⟨p2,p2,p41,p347,True.intro⟩ (by decide +kernel)

theorem p56921 : Nat.Prime 56921 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,1423])
    ⟨p2,p2,p2,p5,p1423,True.intro⟩ (by decide +kernel)

theorem p56923 : Nat.Prime 56923 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,53,179])
    ⟨p2,p3,p53,p179,True.intro⟩ (by decide +kernel)

theorem p56929 : Nat.Prime 56929 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,2,2,2,3,593])
    ⟨p2,p2,p2,p2,p2,p3,p593,True.intro⟩ (by decide +kernel)

theorem p56951 : Nat.Prime 56951 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,5,5,17,67])
    ⟨p2,p5,p5,p17,p67,True.intro⟩ (by decide +kernel)

theorem p57047 : Nat.Prime 57047 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,11,2593])
    ⟨p2,p11,p2593,True.intro⟩ (by decide +kernel)

theorem p57089 : Nat.Prime 57089 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,2,223])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p223,True.intro⟩ (by decide +kernel)

theorem p57131 : Nat.Prime 57131 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,29,197])
    ⟨p2,p5,p29,p197,True.intro⟩ (by decide +kernel)

theorem p57143 : Nat.Prime 57143 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,28571])
    ⟨p2,p28571,True.intro⟩ (by decide +kernel)

theorem p57179 : Nat.Prime 57179 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,23,113])
    ⟨p2,p11,p23,p113,True.intro⟩ (by decide +kernel)

theorem p57223 : Nat.Prime 57223 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,11,17,17])
    ⟨p2,p3,p3,p11,p17,p17,True.intro⟩ (by decide +kernel)

theorem p57259 : Nat.Prime 57259 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3181])
    ⟨p2,p3,p3,p3181,True.intro⟩ (by decide +kernel)

theorem p57329 : Nat.Prime 57329 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,3583])
    ⟨p2,p2,p2,p2,p3583,True.intro⟩ (by decide +kernel)

theorem p57349 : Nat.Prime 57349 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,3,3,3,59])
    ⟨p2,p2,p3,p3,p3,p3,p3,p59,True.intro⟩ (by decide +kernel)

theorem p57367 : Nat.Prime 57367 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3187])
    ⟨p2,p3,p3,p3187,True.intro⟩ (by decide +kernel)

theorem p57373 : Nat.Prime 57373 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,7,683])
    ⟨p2,p2,p3,p7,p683,True.intro⟩ (by decide +kernel)

theorem p57529 : Nat.Prime 57529 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,3,17,47])
    ⟨p2,p2,p2,p3,p3,p17,p47,True.intro⟩ (by decide +kernel)

theorem p57593 : Nat.Prime 57593 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,23,313])
    ⟨p2,p2,p2,p23,p313,True.intro⟩ (by decide +kernel)

theorem p57601 : Nat.Prime 57601 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,2,2,2,3,3,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p5,True.intro⟩ (by decide +kernel)

theorem p57667 : Nat.Prime 57667 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,1373])
    ⟨p2,p3,p7,p1373,True.intro⟩ (by decide +kernel)

theorem p57719 : Nat.Prime 57719 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,28859])
    ⟨p2,p28859,True.intro⟩ (by decide +kernel)

theorem p57773 : Nat.Prime 57773 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,11,13,101])
    ⟨p2,p2,p11,p13,p101,True.intro⟩ (by decide +kernel)

theorem p57791 : Nat.Prime 57791 :=
  prime_packet (g:=26) (width:=17) (qs:=[2,5,5779])
    ⟨p2,p5,p5779,True.intro⟩ (by decide +kernel)

theorem p57853 : Nat.Prime 57853 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,1607])
    ⟨p2,p2,p3,p3,p1607,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

import AllSquareTriples
import TripleFullP000
import TripleFullP013
import TripleFullP001
import TripleFullP003
import TripleFullP002
import TripleFullP008
import TripleFullP014
import TripleFullP005
import TripleFullP004
import TripleFullP006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p23549 : Nat.Prime 23549 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,29,29])
    ⟨p2,p2,p7,p29,p29,True.intro⟩ (by decide +kernel)

theorem p23561 : Nat.Prime 23561 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,19,31])
    ⟨p2,p2,p2,p5,p19,p31,True.intro⟩ (by decide +kernel)

theorem p23563 : Nat.Prime 23563 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,7,11,17])
    ⟨p2,p3,p3,p7,p11,p17,True.intro⟩ (by decide +kernel)

theorem p23567 : Nat.Prime 23567 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11783])
    ⟨p2,p11783,True.intro⟩ (by decide +kernel)

theorem p23593 : Nat.Prime 23593 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,983])
    ⟨p2,p2,p2,p3,p983,True.intro⟩ (by decide +kernel)

theorem p23609 : Nat.Prime 23609 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,13,227])
    ⟨p2,p2,p2,p13,p227,True.intro⟩ (by decide +kernel)

theorem p23629 : Nat.Prime 23629 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,11,179])
    ⟨p2,p2,p3,p11,p179,True.intro⟩ (by decide +kernel)

theorem p23633 : Nat.Prime 23633 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,7,211])
    ⟨p2,p2,p2,p2,p7,p211,True.intro⟩ (by decide +kernel)

theorem p23669 : Nat.Prime 23669 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,61,97])
    ⟨p2,p2,p61,p97,True.intro⟩ (by decide +kernel)

theorem p23671 : Nat.Prime 23671 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,263])
    ⟨p2,p3,p3,p5,p263,True.intro⟩ (by decide +kernel)

theorem p23677 : Nat.Prime 23677 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,1973])
    ⟨p2,p2,p3,p1973,True.intro⟩ (by decide +kernel)

theorem p23741 : Nat.Prime 23741 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1187])
    ⟨p2,p2,p5,p1187,True.intro⟩ (by decide +kernel)

theorem p23761 : Nat.Prime 23761 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,3,3,5,11])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p11,True.intro⟩ (by decide +kernel)

theorem p23767 : Nat.Prime 23767 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,17,233])
    ⟨p2,p3,p17,p233,True.intro⟩ (by decide +kernel)

theorem p23773 : Nat.Prime 23773 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,7,283])
    ⟨p2,p2,p3,p7,p283,True.intro⟩ (by decide +kernel)

theorem p23789 : Nat.Prime 23789 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,19,313])
    ⟨p2,p2,p19,p313,True.intro⟩ (by decide +kernel)

theorem p23813 : Nat.Prime 23813 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5953])
    ⟨p2,p2,p5953,True.intro⟩ (by decide +kernel)

theorem p23819 : Nat.Prime 23819 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11909])
    ⟨p2,p11909,True.intro⟩ (by decide +kernel)

theorem p23831 : Nat.Prime 23831 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,2383])
    ⟨p2,p5,p2383,True.intro⟩ (by decide +kernel)

theorem p23833 : Nat.Prime 23833 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,3,331])
    ⟨p2,p2,p2,p3,p3,p331,True.intro⟩ (by decide +kernel)

theorem p23857 : Nat.Prime 23857 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,7,71])
    ⟨p2,p2,p2,p2,p3,p7,p71,True.intro⟩ (by decide +kernel)

theorem p23873 : Nat.Prime 23873 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,373])
    ⟨p2,p2,p2,p2,p2,p2,p373,True.intro⟩ (by decide +kernel)

theorem p23887 : Nat.Prime 23887 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1327])
    ⟨p2,p3,p3,p1327,True.intro⟩ (by decide +kernel)

theorem p23899 : Nat.Prime 23899 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,569])
    ⟨p2,p3,p7,p569,True.intro⟩ (by decide +kernel)

theorem p23917 : Nat.Prime 23917 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1993])
    ⟨p2,p2,p3,p1993,True.intro⟩ (by decide +kernel)

theorem p23981 : Nat.Prime 23981 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,11,109])
    ⟨p2,p2,p5,p11,p109,True.intro⟩ (by decide +kernel)

theorem p24007 : Nat.Prime 24007 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,3,4001])
    ⟨p2,p3,p4001,True.intro⟩ (by decide +kernel)

theorem p24019 : Nat.Prime 24019 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,4003])
    ⟨p2,p3,p4003,True.intro⟩ (by decide +kernel)

theorem p24023 : Nat.Prime 24023 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,12011])
    ⟨p2,p12011,True.intro⟩ (by decide +kernel)

theorem p24029 : Nat.Prime 24029 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6007])
    ⟨p2,p2,p6007,True.intro⟩ (by decide +kernel)

theorem p24049 : Nat.Prime 24049 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,2,2,2,3,3,167])
    ⟨p2,p2,p2,p2,p3,p3,p167,True.intro⟩ (by decide +kernel)

theorem p24077 : Nat.Prime 24077 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,463])
    ⟨p2,p2,p13,p463,True.intro⟩ (by decide +kernel)

theorem p24097 : Nat.Prime 24097 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,3,251])
    ⟨p2,p2,p2,p2,p2,p3,p251,True.intro⟩ (by decide +kernel)

theorem p24107 : Nat.Prime 24107 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,17,709])
    ⟨p2,p17,p709,True.intro⟩ (by decide +kernel)

theorem p24109 : Nat.Prime 24109 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,7,41])
    ⟨p2,p2,p3,p7,p7,p41,True.intro⟩ (by decide +kernel)

theorem p24121 : Nat.Prime 24121 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,3,3,5,67])
    ⟨p2,p2,p2,p3,p3,p5,p67,True.intro⟩ (by decide +kernel)

theorem p24137 : Nat.Prime 24137 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,431])
    ⟨p2,p2,p2,p7,p431,True.intro⟩ (by decide +kernel)

theorem p24151 : Nat.Prime 24151 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,5,5,7,23])
    ⟨p2,p3,p5,p5,p7,p23,True.intro⟩ (by decide +kernel)

theorem p24179 : Nat.Prime 24179 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,11,157])
    ⟨p2,p7,p11,p157,True.intro⟩ (by decide +kernel)

theorem p24239 : Nat.Prime 24239 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,12119])
    ⟨p2,p12119,True.intro⟩ (by decide +kernel)

theorem p24281 : Nat.Prime 24281 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,607])
    ⟨p2,p2,p2,p5,p607,True.intro⟩ (by decide +kernel)

theorem p24337 : Nat.Prime 24337 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,13,13])
    ⟨p2,p2,p2,p2,p3,p3,p13,p13,True.intro⟩ (by decide +kernel)

theorem p24373 : Nat.Prime 24373 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,3,677])
    ⟨p2,p2,p3,p3,p677,True.intro⟩ (by decide +kernel)

theorem p24379 : Nat.Prime 24379 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,17,239])
    ⟨p2,p3,p17,p239,True.intro⟩ (by decide +kernel)

theorem p24391 : Nat.Prime 24391 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,271])
    ⟨p2,p3,p3,p5,p271,True.intro⟩ (by decide +kernel)

theorem p24413 : Nat.Prime 24413 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,17,359])
    ⟨p2,p2,p17,p359,True.intro⟩ (by decide +kernel)

theorem p24419 : Nat.Prime 24419 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,29,421])
    ⟨p2,p29,p421,True.intro⟩ (by decide +kernel)

theorem p24421 : Nat.Prime 24421 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,5,11,37])
    ⟨p2,p2,p3,p5,p11,p37,True.intro⟩ (by decide +kernel)

theorem p24481 : Nat.Prime 24481 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,3,3,5,17])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p17,True.intro⟩ (by decide +kernel)

theorem p24509 : Nat.Prime 24509 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,557])
    ⟨p2,p2,p11,p557,True.intro⟩ (by decide +kernel)

theorem p24517 : Nat.Prime 24517 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,3,3,227])
    ⟨p2,p2,p3,p3,p3,p227,True.intro⟩ (by decide +kernel)

theorem p24533 : Nat.Prime 24533 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6133])
    ⟨p2,p2,p6133,True.intro⟩ (by decide +kernel)

theorem p24659 : Nat.Prime 24659 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,12329])
    ⟨p2,p12329,True.intro⟩ (by decide +kernel)

theorem p24671 : Nat.Prime 24671 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,2467])
    ⟨p2,p5,p2467,True.intro⟩ (by decide +kernel)

theorem p24677 : Nat.Prime 24677 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,31,199])
    ⟨p2,p2,p31,p199,True.intro⟩ (by decide +kernel)

theorem p24683 : Nat.Prime 24683 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,41,43])
    ⟨p2,p7,p41,p43,True.intro⟩ (by decide +kernel)

theorem p24691 : Nat.Prime 24691 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,823])
    ⟨p2,p3,p5,p823,True.intro⟩ (by decide +kernel)

theorem p24709 : Nat.Prime 24709 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,29,71])
    ⟨p2,p2,p3,p29,p71,True.intro⟩ (by decide +kernel)

theorem p24763 : Nat.Prime 24763 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,4127])
    ⟨p2,p3,p4127,True.intro⟩ (by decide +kernel)

theorem p24767 : Nat.Prime 24767 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,29,61])
    ⟨p2,p7,p29,p61,True.intro⟩ (by decide +kernel)

theorem p24781 : Nat.Prime 24781 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,7,59])
    ⟨p2,p2,p3,p5,p7,p59,True.intro⟩ (by decide +kernel)

theorem p24809 : Nat.Prime 24809 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,7,443])
    ⟨p2,p2,p2,p7,p443,True.intro⟩ (by decide +kernel)

theorem p24821 : Nat.Prime 24821 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,17,73])
    ⟨p2,p2,p5,p17,p73,True.intro⟩ (by decide +kernel)

theorem p24841 : Nat.Prime 24841 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,2,2,3,3,3,5,23])
    ⟨p2,p2,p2,p3,p3,p3,p5,p23,True.intro⟩ (by decide +kernel)

theorem p24847 : Nat.Prime 24847 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,41,101])
    ⟨p2,p3,p41,p101,True.intro⟩ (by decide +kernel)

theorem p24851 : Nat.Prime 24851 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,5,7,71])
    ⟨p2,p5,p5,p7,p71,True.intro⟩ (by decide +kernel)

theorem p24859 : Nat.Prime 24859 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,1381])
    ⟨p2,p3,p3,p1381,True.intro⟩ (by decide +kernel)

theorem p24919 : Nat.Prime 24919 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,4153])
    ⟨p2,p3,p4153,True.intro⟩ (by decide +kernel)

theorem p24923 : Nat.Prime 24923 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,17,733])
    ⟨p2,p17,p733,True.intro⟩ (by decide +kernel)

theorem p24953 : Nat.Prime 24953 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3119])
    ⟨p2,p2,p2,p3119,True.intro⟩ (by decide +kernel)

theorem p24977 : Nat.Prime 24977 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,7,223])
    ⟨p2,p2,p2,p2,p7,p223,True.intro⟩ (by decide +kernel)

theorem p24989 : Nat.Prime 24989 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6247])
    ⟨p2,p2,p6247,True.intro⟩ (by decide +kernel)

theorem p25031 : Nat.Prime 25031 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,2503])
    ⟨p2,p5,p2503,True.intro⟩ (by decide +kernel)

theorem p25073 : Nat.Prime 25073 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1567])
    ⟨p2,p2,p2,p2,p1567,True.intro⟩ (by decide +kernel)

theorem p25097 : Nat.Prime 25097 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3137])
    ⟨p2,p2,p2,p3137,True.intro⟩ (by decide +kernel)

theorem p25169 : Nat.Prime 25169 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,11,11,13])
    ⟨p2,p2,p2,p2,p11,p11,p13,True.intro⟩ (by decide +kernel)

theorem p25183 : Nat.Prime 25183 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,1399])
    ⟨p2,p3,p3,p1399,True.intro⟩ (by decide +kernel)

theorem p25243 : Nat.Prime 25243 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,601])
    ⟨p2,p3,p7,p601,True.intro⟩ (by decide +kernel)

theorem p25247 : Nat.Prime 25247 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13,971])
    ⟨p2,p13,p971,True.intro⟩ (by decide +kernel)

theorem p25261 : Nat.Prime 25261 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,5,421])
    ⟨p2,p2,p3,p5,p421,True.intro⟩ (by decide +kernel)

theorem p25301 : Nat.Prime 25301 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,5,11,23])
    ⟨p2,p2,p5,p5,p11,p23,True.intro⟩ (by decide +kernel)

theorem p25307 : Nat.Prime 25307 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,12653])
    ⟨p2,p12653,True.intro⟩ (by decide +kernel)

theorem p25339 : Nat.Prime 25339 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,41,103])
    ⟨p2,p3,p41,p103,True.intro⟩ (by decide +kernel)

theorem p25343 : Nat.Prime 25343 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,12671])
    ⟨p2,p12671,True.intro⟩ (by decide +kernel)

theorem p25349 : Nat.Prime 25349 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6337])
    ⟨p2,p2,p6337,True.intro⟩ (by decide +kernel)

theorem p25357 : Nat.Prime 25357 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,2113])
    ⟨p2,p2,p3,p2113,True.intro⟩ (by decide +kernel)

theorem p25367 : Nat.Prime 25367 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11,1153])
    ⟨p2,p11,p1153,True.intro⟩ (by decide +kernel)

theorem p25391 : Nat.Prime 25391 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,2539])
    ⟨p2,p5,p2539,True.intro⟩ (by decide +kernel)

theorem p25411 : Nat.Prime 25411 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,5,7,11,11])
    ⟨p2,p3,p5,p7,p11,p11,True.intro⟩ (by decide +kernel)

theorem p25423 : Nat.Prime 25423 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,19,223])
    ⟨p2,p3,p19,p223,True.intro⟩ (by decide +kernel)

theorem p25447 : Nat.Prime 25447 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,4241])
    ⟨p2,p3,p4241,True.intro⟩ (by decide +kernel)

theorem p25453 : Nat.Prime 25453 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,7,101])
    ⟨p2,p2,p3,p3,p7,p101,True.intro⟩ (by decide +kernel)

theorem p25469 : Nat.Prime 25469 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6367])
    ⟨p2,p2,p6367,True.intro⟩ (by decide +kernel)

theorem p25523 : Nat.Prime 25523 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1823])
    ⟨p2,p7,p1823,True.intro⟩ (by decide +kernel)

theorem p25537 : Nat.Prime 25537 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,2,2,2,3,7,19])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p19,True.intro⟩ (by decide +kernel)

theorem p25579 : Nat.Prime 25579 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,7,7,29])
    ⟨p2,p3,p3,p7,p7,p29,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

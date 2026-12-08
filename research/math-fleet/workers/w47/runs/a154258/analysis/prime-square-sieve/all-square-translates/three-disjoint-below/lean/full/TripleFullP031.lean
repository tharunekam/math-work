import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP010
import TripleFullP006
import TripleFullP021
import TripleFullP002
import TripleFullP013
import TripleFullP005
import TripleFullP022
import TripleFullP003
import TripleFullP014
import TripleFullP004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p46381 : Nat.Prime 46381 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,3,5,773])
    ⟨p2,p2,p3,p5,p773,True.intro⟩ (by decide +kernel)

theorem p46447 : Nat.Prime 46447 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7741])
    ⟨p2,p3,p7741,True.intro⟩ (by decide +kernel)

theorem p46489 : Nat.Prime 46489 :=
  prime_packet (g:=29) (width:=17) (qs:=[2,2,2,3,13,149])
    ⟨p2,p2,p2,p3,p13,p149,True.intro⟩ (by decide +kernel)

theorem p46511 : Nat.Prime 46511 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,4651])
    ⟨p2,p5,p4651,True.intro⟩ (by decide +kernel)

theorem p46549 : Nat.Prime 46549 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,3,431])
    ⟨p2,p2,p3,p3,p3,p431,True.intro⟩ (by decide +kernel)

theorem p46589 : Nat.Prime 46589 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,613])
    ⟨p2,p2,p19,p613,True.intro⟩ (by decide +kernel)

theorem p46643 : Nat.Prime 46643 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,23321])
    ⟨p2,p23321,True.intro⟩ (by decide +kernel)

theorem p46703 : Nat.Prime 46703 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,19,1229])
    ⟨p2,p19,p1229,True.intro⟩ (by decide +kernel)

theorem p46727 : Nat.Prime 46727 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,61,383])
    ⟨p2,p61,p383,True.intro⟩ (by decide +kernel)

theorem p46751 : Nat.Prime 46751 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,5,5,11,17])
    ⟨p2,p5,p5,p5,p11,p17,True.intro⟩ (by decide +kernel)

theorem p46757 : Nat.Prime 46757 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11689])
    ⟨p2,p2,p11689,True.intro⟩ (by decide +kernel)

theorem p46769 : Nat.Prime 46769 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,37,79])
    ⟨p2,p2,p2,p2,p37,p79,True.intro⟩ (by decide +kernel)

theorem p46807 : Nat.Prime 46807 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,29,269])
    ⟨p2,p3,p29,p269,True.intro⟩ (by decide +kernel)

theorem p46861 : Nat.Prime 46861 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,5,11,71])
    ⟨p2,p2,p3,p5,p11,p71,True.intro⟩ (by decide +kernel)

theorem p46867 : Nat.Prime 46867 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,73,107])
    ⟨p2,p3,p73,p107,True.intro⟩ (by decide +kernel)

theorem p46933 : Nat.Prime 46933 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3911])
    ⟨p2,p2,p3,p3911,True.intro⟩ (by decide +kernel)

theorem p47017 : Nat.Prime 47017 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,3,653])
    ⟨p2,p2,p2,p3,p3,p653,True.intro⟩ (by decide +kernel)

theorem p47057 : Nat.Prime 47057 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,17,173])
    ⟨p2,p2,p2,p2,p17,p173,True.intro⟩ (by decide +kernel)

theorem p47059 : Nat.Prime 47059 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,11,23,31])
    ⟨p2,p3,p11,p23,p31,True.intro⟩ (by decide +kernel)

theorem p47087 : Nat.Prime 47087 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,13,1811])
    ⟨p2,p13,p1811,True.intro⟩ (by decide +kernel)

theorem p47119 : Nat.Prime 47119 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7853])
    ⟨p2,p3,p7853,True.intro⟩ (by decide +kernel)

theorem p47123 : Nat.Prime 47123 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,23561])
    ⟨p2,p23561,True.intro⟩ (by decide +kernel)

theorem p47161 : Nat.Prime 47161 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,3,3,5,131])
    ⟨p2,p2,p2,p3,p3,p5,p131,True.intro⟩ (by decide +kernel)

theorem p47287 : Nat.Prime 47287 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,37,71])
    ⟨p2,p3,p3,p37,p71,True.intro⟩ (by decide +kernel)

theorem p47297 : Nat.Prime 47297 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,739])
    ⟨p2,p2,p2,p2,p2,p2,p739,True.intro⟩ (by decide +kernel)

theorem p47353 : Nat.Prime 47353 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1973])
    ⟨p2,p2,p2,p3,p1973,True.intro⟩ (by decide +kernel)

theorem p47387 : Nat.Prime 47387 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19,29,43])
    ⟨p2,p19,p29,p43,True.intro⟩ (by decide +kernel)

theorem p47441 : Nat.Prime 47441 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,5,593])
    ⟨p2,p2,p2,p2,p5,p593,True.intro⟩ (by decide +kernel)

theorem p47543 : Nat.Prime 47543 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,2161])
    ⟨p2,p11,p2161,True.intro⟩ (by decide +kernel)

theorem p47711 : Nat.Prime 47711 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,13,367])
    ⟨p2,p5,p13,p367,True.intro⟩ (by decide +kernel)

theorem p47713 : Nat.Prime 47713 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,2,3,7,71])
    ⟨p2,p2,p2,p2,p2,p3,p7,p71,True.intro⟩ (by decide +kernel)

theorem p47717 : Nat.Prime 47717 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,79,151])
    ⟨p2,p2,p79,p151,True.intro⟩ (by decide +kernel)

theorem p47797 : Nat.Prime 47797 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,7,569])
    ⟨p2,p2,p3,p7,p569,True.intro⟩ (by decide +kernel)

theorem p47809 : Nat.Prime 47809 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,2,3,3,83])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p83,True.intro⟩ (by decide +kernel)

theorem p47857 : Nat.Prime 47857 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,3,997])
    ⟨p2,p2,p2,p2,p3,p997,True.intro⟩ (by decide +kernel)

theorem p47911 : Nat.Prime 47911 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,1597])
    ⟨p2,p3,p5,p1597,True.intro⟩ (by decide +kernel)

theorem p47917 : Nat.Prime 47917 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,11,11,11])
    ⟨p2,p2,p3,p3,p11,p11,p11,True.intro⟩ (by decide +kernel)

theorem p47977 : Nat.Prime 47977 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,1999])
    ⟨p2,p2,p2,p3,p1999,True.intro⟩ (by decide +kernel)

theorem p48023 : Nat.Prime 48023 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,13,1847])
    ⟨p2,p13,p1847,True.intro⟩ (by decide +kernel)

theorem p48029 : Nat.Prime 48029 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12007])
    ⟨p2,p2,p12007,True.intro⟩ (by decide +kernel)

theorem p48049 : Nat.Prime 48049 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,2,3,7,11,13])
    ⟨p2,p2,p2,p2,p3,p7,p11,p13,True.intro⟩ (by decide +kernel)

theorem p48073 : Nat.Prime 48073 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,2003])
    ⟨p2,p2,p2,p3,p2003,True.intro⟩ (by decide +kernel)

theorem p48091 : Nat.Prime 48091 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,5,7,229])
    ⟨p2,p3,p5,p7,p229,True.intro⟩ (by decide +kernel)

theorem p48121 : Nat.Prime 48121 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,3,5,401])
    ⟨p2,p2,p2,p3,p5,p401,True.intro⟩ (by decide +kernel)

theorem p48131 : Nat.Prime 48131 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,4813])
    ⟨p2,p5,p4813,True.intro⟩ (by decide +kernel)

theorem p48163 : Nat.Prime 48163 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,23,349])
    ⟨p2,p3,p23,p349,True.intro⟩ (by decide +kernel)

theorem p48179 : Nat.Prime 48179 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,13,17,109])
    ⟨p2,p13,p17,p109,True.intro⟩ (by decide +kernel)

theorem p48239 : Nat.Prime 48239 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,89,271])
    ⟨p2,p89,p271,True.intro⟩ (by decide +kernel)

theorem p48271 : Nat.Prime 48271 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,5,1609])
    ⟨p2,p3,p5,p1609,True.intro⟩ (by decide +kernel)

theorem p48313 : Nat.Prime 48313 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,11,61])
    ⟨p2,p2,p2,p3,p3,p11,p61,True.intro⟩ (by decide +kernel)

theorem p48341 : Nat.Prime 48341 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,2417])
    ⟨p2,p2,p5,p2417,True.intro⟩ (by decide +kernel)

theorem p48353 : Nat.Prime 48353 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,1511])
    ⟨p2,p2,p2,p2,p2,p1511,True.intro⟩ (by decide +kernel)

theorem p48383 : Nat.Prime 48383 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,17,1423])
    ⟨p2,p17,p1423,True.intro⟩ (by decide +kernel)

theorem p48397 : Nat.Prime 48397 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,37,109])
    ⟨p2,p2,p3,p37,p109,True.intro⟩ (by decide +kernel)

theorem p48409 : Nat.Prime 48409 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,3,2017])
    ⟨p2,p2,p2,p3,p2017,True.intro⟩ (by decide +kernel)

theorem p48413 : Nat.Prime 48413 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,7,13,19])
    ⟨p2,p2,p7,p7,p13,p19,True.intro⟩ (by decide +kernel)

theorem p48463 : Nat.Prime 48463 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,41,197])
    ⟨p2,p3,p41,p197,True.intro⟩ (by decide +kernel)

theorem p48473 : Nat.Prime 48473 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,73,83])
    ⟨p2,p2,p2,p73,p83,True.intro⟩ (by decide +kernel)

theorem p48479 : Nat.Prime 48479 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,24239])
    ⟨p2,p24239,True.intro⟩ (by decide +kernel)

theorem p48481 : Nat.Prime 48481 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,2,2,3,5,101])
    ⟨p2,p2,p2,p2,p2,p3,p5,p101,True.intro⟩ (by decide +kernel)

theorem p48487 : Nat.Prime 48487 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,8081])
    ⟨p2,p3,p8081,True.intro⟩ (by decide +kernel)

theorem p48491 : Nat.Prime 48491 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,13,373])
    ⟨p2,p5,p13,p373,True.intro⟩ (by decide +kernel)

theorem p48497 : Nat.Prime 48497 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,7,433])
    ⟨p2,p2,p2,p2,p7,p433,True.intro⟩ (by decide +kernel)

theorem p48527 : Nat.Prime 48527 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,19,1277])
    ⟨p2,p19,p1277,True.intro⟩ (by decide +kernel)

theorem p48533 : Nat.Prime 48533 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,1103])
    ⟨p2,p2,p11,p1103,True.intro⟩ (by decide +kernel)

theorem p48539 : Nat.Prime 48539 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,3467])
    ⟨p2,p7,p3467,True.intro⟩ (by decide +kernel)

theorem p48563 : Nat.Prime 48563 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,24281])
    ⟨p2,p24281,True.intro⟩ (by decide +kernel)

theorem p48571 : Nat.Prime 48571 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,1619])
    ⟨p2,p3,p5,p1619,True.intro⟩ (by decide +kernel)

theorem p48649 : Nat.Prime 48649 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,2027])
    ⟨p2,p2,p2,p3,p2027,True.intro⟩ (by decide +kernel)

theorem p48731 : Nat.Prime 48731 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,11,443])
    ⟨p2,p5,p11,p443,True.intro⟩ (by decide +kernel)

theorem p48751 : Nat.Prime 48751 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,5,5,13])
    ⟨p2,p3,p5,p5,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p48761 : Nat.Prime 48761 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,23,53])
    ⟨p2,p2,p2,p5,p23,p53,True.intro⟩ (by decide +kernel)

theorem p48787 : Nat.Prime 48787 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,47,173])
    ⟨p2,p3,p47,p173,True.intro⟩ (by decide +kernel)

theorem p48799 : Nat.Prime 48799 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,2711])
    ⟨p2,p3,p3,p2711,True.intro⟩ (by decide +kernel)

theorem p48869 : Nat.Prime 48869 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,643])
    ⟨p2,p2,p19,p643,True.intro⟩ (by decide +kernel)

theorem p48889 : Nat.Prime 48889 :=
  prime_packet (g:=34) (width:=17) (qs:=[2,2,2,3,3,7,97])
    ⟨p2,p2,p2,p3,p3,p7,p97,True.intro⟩ (by decide +kernel)

theorem p48953 : Nat.Prime 48953 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,29,211])
    ⟨p2,p2,p2,p29,p211,True.intro⟩ (by decide +kernel)

theorem p49003 : Nat.Prime 49003 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,3,8167])
    ⟨p2,p3,p8167,True.intro⟩ (by decide +kernel)

theorem p49019 : Nat.Prime 49019 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,24509])
    ⟨p2,p24509,True.intro⟩ (by decide +kernel)

theorem p49033 : Nat.Prime 49033 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,3,3,3,227])
    ⟨p2,p2,p2,p3,p3,p3,p227,True.intro⟩ (by decide +kernel)

theorem p49037 : Nat.Prime 49037 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13,23,41])
    ⟨p2,p2,p13,p23,p41,True.intro⟩ (by decide +kernel)

theorem p49043 : Nat.Prime 49043 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,31,113])
    ⟨p2,p7,p31,p113,True.intro⟩ (by decide +kernel)

theorem p49109 : Nat.Prime 49109 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12277])
    ⟨p2,p2,p12277,True.intro⟩ (by decide +kernel)

theorem p49139 : Nat.Prime 49139 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,79,311])
    ⟨p2,p79,p311,True.intro⟩ (by decide +kernel)

theorem p49157 : Nat.Prime 49157 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12289])
    ⟨p2,p2,p12289,True.intro⟩ (by decide +kernel)

theorem p49279 : Nat.Prime 49279 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,43,191])
    ⟨p2,p3,p43,p191,True.intro⟩ (by decide +kernel)

theorem p49297 : Nat.Prime 49297 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,3,13,79])
    ⟨p2,p2,p2,p2,p3,p13,p79,True.intro⟩ (by decide +kernel)

theorem p49331 : Nat.Prime 49331 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,4933])
    ⟨p2,p5,p4933,True.intro⟩ (by decide +kernel)

theorem p49363 : Nat.Prime 49363 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,19,433])
    ⟨p2,p3,p19,p433,True.intro⟩ (by decide +kernel)

theorem p49409 : Nat.Prime 49409 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,2,193])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p193,True.intro⟩ (by decide +kernel)

theorem p49417 : Nat.Prime 49417 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,29,71])
    ⟨p2,p2,p2,p3,p29,p71,True.intro⟩ (by decide +kernel)

theorem p49459 : Nat.Prime 49459 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,8243])
    ⟨p2,p3,p8243,True.intro⟩ (by decide +kernel)

theorem p49477 : Nat.Prime 49477 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,3,7,19,31])
    ⟨p2,p2,p3,p7,p19,p31,True.intro⟩ (by decide +kernel)

theorem p49481 : Nat.Prime 49481 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,1237])
    ⟨p2,p2,p2,p5,p1237,True.intro⟩ (by decide +kernel)

theorem p49537 : Nat.Prime 49537 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,2,2,2,3,3,43])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p43,True.intro⟩ (by decide +kernel)

theorem p49549 : Nat.Prime 49549 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,4129])
    ⟨p2,p2,p3,p4129,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

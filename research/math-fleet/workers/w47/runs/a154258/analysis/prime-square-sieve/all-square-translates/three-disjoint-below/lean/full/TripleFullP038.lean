import AllSquareTriples
import TripleFullP000
import TripleFullP015
import TripleFullP002
import TripleFullP001
import TripleFullP006
import TripleFullP008
import TripleFullP012
import TripleFullP028
import TripleFullP029
import TripleFullP004
import TripleFullP003
import TripleFullP020

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p77983 : Nat.Prime 77983 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,41,317])
    ⟨p2,p3,p41,p317,True.intro⟩ (by decide +kernel)

theorem p78007 : Nat.Prime 78007 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13001])
    ⟨p2,p3,p13001,True.intro⟩ (by decide +kernel)

theorem p78059 : Nat.Prime 78059 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,31,1259])
    ⟨p2,p31,p1259,True.intro⟩ (by decide +kernel)

theorem p78157 : Nat.Prime 78157 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,3,13,167])
    ⟨p2,p2,p3,p3,p13,p167,True.intro⟩ (by decide +kernel)

theorem p78163 : Nat.Prime 78163 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,1861])
    ⟨p2,p3,p7,p1861,True.intro⟩ (by decide +kernel)

theorem p78203 : Nat.Prime 78203 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,61,641])
    ⟨p2,p61,p641,True.intro⟩ (by decide +kernel)

theorem p78241 : Nat.Prime 78241 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,2,2,3,5,163])
    ⟨p2,p2,p2,p2,p2,p3,p5,p163,True.intro⟩ (by decide +kernel)

theorem p78259 : Nat.Prime 78259 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,13043])
    ⟨p2,p3,p13043,True.intro⟩ (by decide +kernel)

theorem p78367 : Nat.Prime 78367 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,37,353])
    ⟨p2,p3,p37,p353,True.intro⟩ (by decide +kernel)

theorem p78427 : Nat.Prime 78427 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4357])
    ⟨p2,p3,p3,p4357,True.intro⟩ (by decide +kernel)

theorem p78487 : Nat.Prime 78487 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,103,127])
    ⟨p2,p3,p103,p127,True.intro⟩ (by decide +kernel)

theorem p78571 : Nat.Prime 78571 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,3,5,97])
    ⟨p2,p3,p3,p3,p3,p5,p97,True.intro⟩ (by decide +kernel)

theorem p78593 : Nat.Prime 78593 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,2,307])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p307,True.intro⟩ (by decide +kernel)

theorem p78649 : Nat.Prime 78649 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,29,113])
    ⟨p2,p2,p2,p3,p29,p113,True.intro⟩ (by decide +kernel)

theorem p78803 : Nat.Prime 78803 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,31,31,41])
    ⟨p2,p31,p31,p41,True.intro⟩ (by decide +kernel)

theorem p78853 : Nat.Prime 78853 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,6571])
    ⟨p2,p2,p3,p6571,True.intro⟩ (by decide +kernel)

theorem p78901 : Nat.Prime 78901 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,5,5,263])
    ⟨p2,p2,p3,p5,p5,p263,True.intro⟩ (by decide +kernel)

theorem p79087 : Nat.Prime 79087 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,7,269])
    ⟨p2,p3,p7,p7,p269,True.intro⟩ (by decide +kernel)

theorem p79181 : Nat.Prime 79181 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,37,107])
    ⟨p2,p2,p5,p37,p107,True.intro⟩ (by decide +kernel)

theorem p79193 : Nat.Prime 79193 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,19,521])
    ⟨p2,p2,p2,p19,p521,True.intro⟩ (by decide +kernel)

theorem p79201 : Nat.Prime 79201 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,3,3,5,5,11])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p5,p11,True.intro⟩ (by decide +kernel)

theorem p79229 : Nat.Prime 79229 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,29,683])
    ⟨p2,p2,p29,p683,True.intro⟩ (by decide +kernel)

theorem p79273 : Nat.Prime 79273 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,3,367])
    ⟨p2,p2,p2,p3,p3,p3,p367,True.intro⟩ (by decide +kernel)

theorem p79337 : Nat.Prime 79337 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,47,211])
    ⟨p2,p2,p2,p47,p211,True.intro⟩ (by decide +kernel)

theorem p79349 : Nat.Prime 79349 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,83,239])
    ⟨p2,p2,p83,p239,True.intro⟩ (by decide +kernel)

theorem p79423 : Nat.Prime 79423 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,31,61])
    ⟨p2,p3,p7,p31,p61,True.intro⟩ (by decide +kernel)

theorem p79433 : Nat.Prime 79433 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,9929])
    ⟨p2,p2,p2,p9929,True.intro⟩ (by decide +kernel)

theorem p79559 : Nat.Prime 79559 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,39779])
    ⟨p2,p39779,True.intro⟩ (by decide +kernel)

theorem p79699 : Nat.Prime 79699 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,37,359])
    ⟨p2,p3,p37,p359,True.intro⟩ (by decide +kernel)

theorem p79801 : Nat.Prime 79801 :=
  prime_packet (g:=23) (width:=18) (qs:=[2,2,2,3,5,5,7,19])
    ⟨p2,p2,p2,p3,p5,p5,p7,p19,True.intro⟩ (by decide +kernel)

theorem p79847 : Nat.Prime 79847 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,13,37,83])
    ⟨p2,p13,p37,p83,True.intro⟩ (by decide +kernel)

theorem p79939 : Nat.Prime 79939 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4441])
    ⟨p2,p3,p3,p4441,True.intro⟩ (by decide +kernel)

theorem p79999 : Nat.Prime 79999 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,67,199])
    ⟨p2,p3,p67,p199,True.intro⟩ (by decide +kernel)

theorem p80077 : Nat.Prime 80077 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,6673])
    ⟨p2,p2,p3,p6673,True.intro⟩ (by decide +kernel)

theorem p80107 : Nat.Prime 80107 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,13,13,79])
    ⟨p2,p3,p13,p13,p79,True.intro⟩ (by decide +kernel)

theorem p80153 : Nat.Prime 80153 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,43,233])
    ⟨p2,p2,p2,p43,p233,True.intro⟩ (by decide +kernel)

theorem p80177 : Nat.Prime 80177 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5011])
    ⟨p2,p2,p2,p2,p5011,True.intro⟩ (by decide +kernel)

theorem p80263 : Nat.Prime 80263 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,7,7,7,13])
    ⟨p2,p3,p3,p7,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p80309 : Nat.Prime 80309 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17,1181])
    ⟨p2,p2,p17,p1181,True.intro⟩ (by decide +kernel)

theorem p80513 : Nat.Prime 80513 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,17,37])
    ⟨p2,p2,p2,p2,p2,p2,p2,p17,p37,True.intro⟩ (by decide +kernel)

theorem p80567 : Nat.Prime 80567 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,40283])
    ⟨p2,p40283,True.intro⟩ (by decide +kernel)

theorem p80599 : Nat.Prime 80599 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,19,101])
    ⟨p2,p3,p7,p19,p101,True.intro⟩ (by decide +kernel)

theorem p80611 : Nat.Prime 80611 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,2687])
    ⟨p2,p3,p5,p2687,True.intro⟩ (by decide +kernel)

theorem p80627 : Nat.Prime 80627 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,13,443])
    ⟨p2,p7,p13,p443,True.intro⟩ (by decide +kernel)

theorem p80657 : Nat.Prime 80657 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,71,71])
    ⟨p2,p2,p2,p2,p71,p71,True.intro⟩ (by decide +kernel)

theorem p80677 : Nat.Prime 80677 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,3,3,83])
    ⟨p2,p2,p3,p3,p3,p3,p3,p83,True.intro⟩ (by decide +kernel)

theorem p80749 : Nat.Prime 80749 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,2243])
    ⟨p2,p2,p3,p3,p2243,True.intro⟩ (by decide +kernel)

theorem p80803 : Nat.Prime 80803 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,67,67])
    ⟨p2,p3,p3,p67,p67,True.intro⟩ (by decide +kernel)

theorem p80909 : Nat.Prime 80909 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,113,179])
    ⟨p2,p2,p113,p179,True.intro⟩ (by decide +kernel)

theorem p80933 : Nat.Prime 80933 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,20233])
    ⟨p2,p2,p20233,True.intro⟩ (by decide +kernel)

theorem p81013 : Nat.Prime 81013 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,43,157])
    ⟨p2,p2,p3,p43,p157,True.intro⟩ (by decide +kernel)

theorem p81023 : Nat.Prime 81023 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,17,2383])
    ⟨p2,p17,p2383,True.intro⟩ (by decide +kernel)

theorem p81043 : Nat.Prime 81043 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,13,1039])
    ⟨p2,p3,p13,p1039,True.intro⟩ (by decide +kernel)

theorem p81049 : Nat.Prime 81049 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,11,307])
    ⟨p2,p2,p2,p3,p11,p307,True.intro⟩ (by decide +kernel)

theorem p81077 : Nat.Prime 81077 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,20269])
    ⟨p2,p2,p20269,True.intro⟩ (by decide +kernel)

theorem p81097 : Nat.Prime 81097 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,31,109])
    ⟨p2,p2,p2,p3,p31,p109,True.intro⟩ (by decide +kernel)

theorem p81101 : Nat.Prime 81101 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5,811])
    ⟨p2,p2,p5,p5,p811,True.intro⟩ (by decide +kernel)

theorem p81157 : Nat.Prime 81157 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,6763])
    ⟨p2,p2,p3,p6763,True.intro⟩ (by decide +kernel)

theorem p81239 : Nat.Prime 81239 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,151,269])
    ⟨p2,p151,p269,True.intro⟩ (by decide +kernel)

theorem p81283 : Nat.Prime 81283 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,19,23,31])
    ⟨p2,p3,p19,p23,p31,True.intro⟩ (by decide +kernel)

theorem p81307 : Nat.Prime 81307 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,4517])
    ⟨p2,p3,p3,p4517,True.intro⟩ (by decide +kernel)

theorem p81331 : Nat.Prime 81331 :=
  prime_packet (g:=12) (width:=18) (qs:=[2,3,5,2711])
    ⟨p2,p3,p5,p2711,True.intro⟩ (by decide +kernel)

theorem p81349 : Nat.Prime 81349 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,6779])
    ⟨p2,p2,p3,p6779,True.intro⟩ (by decide +kernel)

theorem p81371 : Nat.Prime 81371 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,79,103])
    ⟨p2,p5,p79,p103,True.intro⟩ (by decide +kernel)

theorem p81409 : Nat.Prime 81409 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,2,2,2,2,3,53])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p53,True.intro⟩ (by decide +kernel)

theorem p81547 : Nat.Prime 81547 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13591])
    ⟨p2,p3,p13591,True.intro⟩ (by decide +kernel)

theorem p81551 : Nat.Prime 81551 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,5,7,233])
    ⟨p2,p5,p5,p7,p233,True.intro⟩ (by decide +kernel)

theorem p81559 : Nat.Prime 81559 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,23,197])
    ⟨p2,p3,p3,p23,p197,True.intro⟩ (by decide +kernel)

theorem p81701 : Nat.Prime 81701 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5,19,43])
    ⟨p2,p2,p5,p5,p19,p43,True.intro⟩ (by decide +kernel)

theorem p81707 : Nat.Prime 81707 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,40853])
    ⟨p2,p40853,True.intro⟩ (by decide +kernel)

theorem p81737 : Nat.Prime 81737 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,17,601])
    ⟨p2,p2,p2,p17,p601,True.intro⟩ (by decide +kernel)

theorem p81773 : Nat.Prime 81773 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,20443])
    ⟨p2,p2,p20443,True.intro⟩ (by decide +kernel)

theorem p81847 : Nat.Prime 81847 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4547])
    ⟨p2,p3,p3,p4547,True.intro⟩ (by decide +kernel)

theorem p81883 : Nat.Prime 81883 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4549])
    ⟨p2,p3,p3,p4549,True.intro⟩ (by decide +kernel)

theorem p81931 : Nat.Prime 81931 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,2731])
    ⟨p2,p3,p5,p2731,True.intro⟩ (by decide +kernel)

theorem p81943 : Nat.Prime 81943 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,7,1951])
    ⟨p2,p3,p7,p1951,True.intro⟩ (by decide +kernel)

theorem p81953 : Nat.Prime 81953 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,13,197])
    ⟨p2,p2,p2,p2,p2,p13,p197,True.intro⟩ (by decide +kernel)

theorem p81971 : Nat.Prime 81971 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7,1171])
    ⟨p2,p5,p7,p1171,True.intro⟩ (by decide +kernel)

theorem p82013 : Nat.Prime 82013 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,7,29,101])
    ⟨p2,p2,p7,p29,p101,True.intro⟩ (by decide +kernel)

theorem p82051 : Nat.Prime 82051 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,5,547])
    ⟨p2,p3,p5,p5,p547,True.intro⟩ (by decide +kernel)

theorem p82067 : Nat.Prime 82067 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,37,1109])
    ⟨p2,p37,p1109,True.intro⟩ (by decide +kernel)

theorem p82189 : Nat.Prime 82189 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,3,3,761])
    ⟨p2,p2,p3,p3,p3,p761,True.intro⟩ (by decide +kernel)

theorem p82193 : Nat.Prime 82193 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,11,467])
    ⟨p2,p2,p2,p2,p11,p467,True.intro⟩ (by decide +kernel)

theorem p82207 : Nat.Prime 82207 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4567])
    ⟨p2,p3,p3,p4567,True.intro⟩ (by decide +kernel)

theorem p82237 : Nat.Prime 82237 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,7,11,89])
    ⟨p2,p2,p3,p7,p11,p89,True.intro⟩ (by decide +kernel)

theorem p82261 : Nat.Prime 82261 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,3,5,457])
    ⟨p2,p2,p3,p3,p5,p457,True.intro⟩ (by decide +kernel)

theorem p82267 : Nat.Prime 82267 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,13711])
    ⟨p2,p3,p13711,True.intro⟩ (by decide +kernel)

theorem p82279 : Nat.Prime 82279 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,7,653])
    ⟨p2,p3,p3,p7,p653,True.intro⟩ (by decide +kernel)

theorem p82373 : Nat.Prime 82373 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,20593])
    ⟨p2,p2,p20593,True.intro⟩ (by decide +kernel)

theorem p82387 : Nat.Prime 82387 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,23,199])
    ⟨p2,p3,p3,p23,p199,True.intro⟩ (by decide +kernel)

theorem p82463 : Nat.Prime 82463 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,41231])
    ⟨p2,p41231,True.intro⟩ (by decide +kernel)

theorem p82469 : Nat.Prime 82469 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,53,389])
    ⟨p2,p2,p53,p389,True.intro⟩ (by decide +kernel)

theorem p82483 : Nat.Prime 82483 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,59,233])
    ⟨p2,p3,p59,p233,True.intro⟩ (by decide +kernel)

theorem p82507 : Nat.Prime 82507 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,13751])
    ⟨p2,p3,p13751,True.intro⟩ (by decide +kernel)

theorem p82561 : Nat.Prime 82561 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,2,2,3,5,43])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p43,True.intro⟩ (by decide +kernel)

theorem p82613 : Nat.Prime 82613 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,19,1087])
    ⟨p2,p2,p19,p1087,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

import FourSetWitness
import FourProofP000
import FourProofP003
import FourProofP002
import FourProofP004
import FourProofP001
import FourProofP005
import FourProofP007
import FourProofP006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p32707 : Nat.Prime 32707 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,23,79])
    ⟨p2,p3,p3,p23,p79,True.intro⟩ (by decide +kernel)

theorem p33023 : Nat.Prime 33023 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,19,79])
    ⟨p2,p11,p19,p79,True.intro⟩ (by decide +kernel)

theorem p33191 : Nat.Prime 33191 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,3319])
    ⟨p2,p5,p3319,True.intro⟩ (by decide +kernel)

theorem p33577 : Nat.Prime 33577 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,1399])
    ⟨p2,p2,p2,p3,p1399,True.intro⟩ (by decide +kernel)

theorem p34211 : Nat.Prime 34211 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,11,311])
    ⟨p2,p5,p11,p311,True.intro⟩ (by decide +kernel)

theorem p34471 : Nat.Prime 34471 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,5,383])
    ⟨p2,p3,p3,p5,p383,True.intro⟩ (by decide +kernel)

theorem p34499 : Nat.Prime 34499 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,47,367])
    ⟨p2,p47,p367,True.intro⟩ (by decide +kernel)

theorem p34759 : Nat.Prime 34759 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,3,1931])
    ⟨p2,p3,p3,p1931,True.intro⟩ (by decide +kernel)

theorem p34807 : Nat.Prime 34807 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5801])
    ⟨p2,p3,p5801,True.intro⟩ (by decide +kernel)

theorem p34883 : Nat.Prime 34883 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,107,163])
    ⟨p2,p107,p163,True.intro⟩ (by decide +kernel)

theorem p35327 : Nat.Prime 35327 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,17,1039])
    ⟨p2,p17,p1039,True.intro⟩ (by decide +kernel)

theorem p35449 : Nat.Prime 35449 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,3,7,211])
    ⟨p2,p2,p2,p3,p7,p211,True.intro⟩ (by decide +kernel)

theorem p35863 : Nat.Prime 35863 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,43,139])
    ⟨p2,p3,p43,p139,True.intro⟩ (by decide +kernel)

theorem p36061 : Nat.Prime 36061 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,601])
    ⟨p2,p2,p3,p5,p601,True.intro⟩ (by decide +kernel)

theorem p36479 : Nat.Prime 36479 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,13,23,61])
    ⟨p2,p13,p23,p61,True.intro⟩ (by decide +kernel)

theorem p36629 : Nat.Prime 36629 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,9157])
    ⟨p2,p2,p9157,True.intro⟩ (by decide +kernel)

theorem p37243 : Nat.Prime 37243 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,2069])
    ⟨p2,p3,p3,p2069,True.intro⟩ (by decide +kernel)

theorem p37379 : Nat.Prime 37379 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,1699])
    ⟨p2,p11,p1699,True.intro⟩ (by decide +kernel)

theorem p37463 : Nat.Prime 37463 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,18731])
    ⟨p2,p18731,True.intro⟩ (by decide +kernel)

theorem p37483 : Nat.Prime 37483 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,6247])
    ⟨p2,p3,p6247,True.intro⟩ (by decide +kernel)

theorem p37517 : Nat.Prime 37517 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,83,113])
    ⟨p2,p2,p83,p113,True.intro⟩ (by decide +kernel)

theorem p37571 : Nat.Prime 37571 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,13,17,17])
    ⟨p2,p5,p13,p17,p17,True.intro⟩ (by decide +kernel)

theorem p37967 : Nat.Prime 37967 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,41,463])
    ⟨p2,p41,p463,True.intro⟩ (by decide +kernel)

theorem p38803 : Nat.Prime 38803 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,29,223])
    ⟨p2,p3,p29,p223,True.intro⟩ (by decide +kernel)

theorem p38873 : Nat.Prime 38873 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,43,113])
    ⟨p2,p2,p2,p43,p113,True.intro⟩ (by decide +kernel)

theorem p39313 : Nat.Prime 39313 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,2,2,3,3,3,7,13])
    ⟨p2,p2,p2,p2,p3,p3,p3,p7,p13,True.intro⟩ (by decide +kernel)

theorem p39569 : Nat.Prime 39569 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2473])
    ⟨p2,p2,p2,p2,p2473,True.intro⟩ (by decide +kernel)

theorem p40037 : Nat.Prime 40037 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10009])
    ⟨p2,p2,p10009,True.intro⟩ (by decide +kernel)

theorem p40433 : Nat.Prime 40433 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,7,19,19])
    ⟨p2,p2,p2,p2,p7,p19,p19,True.intro⟩ (by decide +kernel)

theorem p40823 : Nat.Prime 40823 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,20411])
    ⟨p2,p20411,True.intro⟩ (by decide +kernel)

theorem p41381 : Nat.Prime 41381 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,2069])
    ⟨p2,p2,p5,p2069,True.intro⟩ (by decide +kernel)

theorem p41519 : Nat.Prime 41519 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,20759])
    ⟨p2,p20759,True.intro⟩ (by decide +kernel)

theorem p41609 : Nat.Prime 41609 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,7,743])
    ⟨p2,p2,p2,p7,p743,True.intro⟩ (by decide +kernel)

theorem p42193 : Nat.Prime 42193 :=
  prime_packet (g:=15) (width:=17) (qs:=[2,2,2,2,3,3,293])
    ⟨p2,p2,p2,p2,p3,p3,p293,True.intro⟩ (by decide +kernel)

theorem p42923 : Nat.Prime 42923 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,11,1951])
    ⟨p2,p11,p1951,True.intro⟩ (by decide +kernel)

theorem p44089 : Nat.Prime 44089 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,3,11,167])
    ⟨p2,p2,p2,p3,p11,p167,True.intro⟩ (by decide +kernel)

theorem p44519 : Nat.Prime 44519 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,22259])
    ⟨p2,p22259,True.intro⟩ (by decide +kernel)

theorem p46229 : Nat.Prime 46229 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,13,127])
    ⟨p2,p2,p7,p13,p127,True.intro⟩ (by decide +kernel)

theorem p46691 : Nat.Prime 46691 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,7,23,29])
    ⟨p2,p5,p7,p23,p29,True.intro⟩ (by decide +kernel)

theorem p46727 : Nat.Prime 46727 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,61,383])
    ⟨p2,p61,p383,True.intro⟩ (by decide +kernel)

theorem p46817 : Nat.Prime 46817 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,7,11,19])
    ⟨p2,p2,p2,p2,p2,p7,p11,p19,True.intro⟩ (by decide +kernel)

theorem p46933 : Nat.Prime 46933 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3911])
    ⟨p2,p2,p3,p3911,True.intro⟩ (by decide +kernel)

theorem p47189 : Nat.Prime 47189 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,47,251])
    ⟨p2,p2,p47,p251,True.intro⟩ (by decide +kernel)

theorem p47237 : Nat.Prime 47237 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,7,241])
    ⟨p2,p2,p7,p7,p241,True.intro⟩ (by decide +kernel)

theorem p47287 : Nat.Prime 47287 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,37,71])
    ⟨p2,p3,p3,p37,p71,True.intro⟩ (by decide +kernel)

theorem p47591 : Nat.Prime 47591 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,4759])
    ⟨p2,p5,p4759,True.intro⟩ (by decide +kernel)

theorem p48341 : Nat.Prime 48341 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,2417])
    ⟨p2,p2,p5,p2417,True.intro⟩ (by decide +kernel)

theorem p49201 : Nat.Prime 49201 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,3,5,5,41])
    ⟨p2,p2,p2,p2,p3,p5,p5,p41,True.intro⟩ (by decide +kernel)

theorem p49727 : Nat.Prime 49727 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,23,23,47])
    ⟨p2,p23,p23,p47,True.intro⟩ (by decide +kernel)

theorem p49811 : Nat.Prime 49811 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,17,293])
    ⟨p2,p5,p17,p293,True.intro⟩ (by decide +kernel)

theorem p49999 : Nat.Prime 49999 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,13,641])
    ⟨p2,p3,p13,p641,True.intro⟩ (by decide +kernel)

theorem p50707 : Nat.Prime 50707 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,3,313])
    ⟨p2,p3,p3,p3,p3,p313,True.intro⟩ (by decide +kernel)

theorem p50777 : Nat.Prime 50777 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,11,577])
    ⟨p2,p2,p2,p11,p577,True.intro⟩ (by decide +kernel)

theorem p50789 : Nat.Prime 50789 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12697])
    ⟨p2,p2,p12697,True.intro⟩ (by decide +kernel)

theorem p51131 : Nat.Prime 51131 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,5113])
    ⟨p2,p5,p5113,True.intro⟩ (by decide +kernel)

theorem p51169 : Nat.Prime 51169 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,2,2,2,3,13,41])
    ⟨p2,p2,p2,p2,p2,p3,p13,p41,True.intro⟩ (by decide +kernel)

theorem p51521 : Nat.Prime 51521 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,5,7,23])
    ⟨p2,p2,p2,p2,p2,p2,p5,p7,p23,True.intro⟩ (by decide +kernel)

theorem p52021 : Nat.Prime 52021 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,5,17,17])
    ⟨p2,p2,p3,p3,p5,p17,p17,True.intro⟩ (by decide +kernel)

theorem p52433 : Nat.Prime 52433 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,29,113])
    ⟨p2,p2,p2,p2,p29,p113,True.intro⟩ (by decide +kernel)

theorem p52889 : Nat.Prime 52889 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,11,601])
    ⟨p2,p2,p2,p11,p601,True.intro⟩ (by decide +kernel)

theorem p53171 : Nat.Prime 53171 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,13,409])
    ⟨p2,p5,p13,p409,True.intro⟩ (by decide +kernel)

theorem p54287 : Nat.Prime 54287 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,27143])
    ⟨p2,p27143,True.intro⟩ (by decide +kernel)

theorem p54331 : Nat.Prime 54331 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,1811])
    ⟨p2,p3,p5,p1811,True.intro⟩ (by decide +kernel)

theorem p54497 : Nat.Prime 54497 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,13,131])
    ⟨p2,p2,p2,p2,p2,p13,p131,True.intro⟩ (by decide +kernel)

theorem p54773 : Nat.Prime 54773 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13693])
    ⟨p2,p2,p13693,True.intro⟩ (by decide +kernel)

theorem p55103 : Nat.Prime 55103 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,27551])
    ⟨p2,p27551,True.intro⟩ (by decide +kernel)

theorem p56569 : Nat.Prime 56569 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,3,2357])
    ⟨p2,p2,p2,p3,p2357,True.intro⟩ (by decide +kernel)

theorem p56713 : Nat.Prime 56713 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,17,139])
    ⟨p2,p2,p2,p3,p17,p139,True.intro⟩ (by decide +kernel)

theorem p56783 : Nat.Prime 56783 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,29,89])
    ⟨p2,p11,p29,p89,True.intro⟩ (by decide +kernel)

theorem p56923 : Nat.Prime 56923 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,53,179])
    ⟨p2,p3,p53,p179,True.intro⟩ (by decide +kernel)

theorem p56957 : Nat.Prime 56957 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,29,491])
    ⟨p2,p2,p29,p491,True.intro⟩ (by decide +kernel)

theorem p57119 : Nat.Prime 57119 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,28559])
    ⟨p2,p28559,True.intro⟩ (by decide +kernel)

theorem p57193 : Nat.Prime 57193 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,2383])
    ⟨p2,p2,p2,p3,p2383,True.intro⟩ (by decide +kernel)

theorem p57527 : Nat.Prime 57527 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,7,587])
    ⟨p2,p7,p7,p587,True.intro⟩ (by decide +kernel)

theorem p57923 : Nat.Prime 57923 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,28961])
    ⟨p2,p28961,True.intro⟩ (by decide +kernel)

theorem p58073 : Nat.Prime 58073 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,7,17,61])
    ⟨p2,p2,p2,p7,p17,p61,True.intro⟩ (by decide +kernel)

theorem p58271 : Nat.Prime 58271 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,5827])
    ⟨p2,p5,p5827,True.intro⟩ (by decide +kernel)

theorem p58907 : Nat.Prime 58907 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,29453])
    ⟨p2,p29453,True.intro⟩ (by decide +kernel)

theorem p59929 : Nat.Prime 59929 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,2,2,3,11,227])
    ⟨p2,p2,p2,p3,p11,p227,True.intro⟩ (by decide +kernel)

theorem p60271 : Nat.Prime 60271 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,7,7,41])
    ⟨p2,p3,p5,p7,p7,p41,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory

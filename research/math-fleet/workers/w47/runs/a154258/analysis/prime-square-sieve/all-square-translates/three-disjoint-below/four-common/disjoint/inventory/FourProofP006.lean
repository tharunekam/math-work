import FourSetWitness
import FourProofP000
import FourProofP004
import FourProofP001
import FourProofP002
import FourProofP003
import FourProofP005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p11393 : Nat.Prime 11393 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,89])
    ⟨p2,p2,p2,p2,p2,p2,p2,p89,True.intro⟩ (by decide +kernel)

theorem p11423 : Nat.Prime 11423 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,5711])
    ⟨p2,p5711,True.intro⟩ (by decide +kernel)

theorem p11447 : Nat.Prime 11447 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,59,97])
    ⟨p2,p59,p97,True.intro⟩ (by decide +kernel)

theorem p11471 : Nat.Prime 11471 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,31,37])
    ⟨p2,p5,p31,p37,True.intro⟩ (by decide +kernel)

theorem p11503 : Nat.Prime 11503 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,3,3,71])
    ⟨p2,p3,p3,p3,p3,p71,True.intro⟩ (by decide +kernel)

theorem p11527 : Nat.Prime 11527 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,17,113])
    ⟨p2,p3,p17,p113,True.intro⟩ (by decide +kernel)

theorem p11777 : Nat.Prime 11777 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p23,True.intro⟩ (by decide +kernel)

theorem p11831 : Nat.Prime 11831 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,7,13,13])
    ⟨p2,p5,p7,p13,p13,True.intro⟩ (by decide +kernel)

theorem p11867 : Nat.Prime 11867 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,17,349])
    ⟨p2,p17,p349,True.intro⟩ (by decide +kernel)

theorem p11909 : Nat.Prime 11909 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,13,229])
    ⟨p2,p2,p13,p229,True.intro⟩ (by decide +kernel)

theorem p12071 : Nat.Prime 12071 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,17,71])
    ⟨p2,p5,p17,p71,True.intro⟩ (by decide +kernel)

theorem p12109 : Nat.Prime 12109 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,1009])
    ⟨p2,p2,p3,p1009,True.intro⟩ (by decide +kernel)

theorem p12119 : Nat.Prime 12119 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,73,83])
    ⟨p2,p73,p83,True.intro⟩ (by decide +kernel)

theorem p12157 : Nat.Prime 12157 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1013])
    ⟨p2,p2,p3,p1013,True.intro⟩ (by decide +kernel)

theorem p12211 : Nat.Prime 12211 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,11,37])
    ⟨p2,p3,p5,p11,p37,True.intro⟩ (by decide +kernel)

theorem p12239 : Nat.Prime 12239 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,29,211])
    ⟨p2,p29,p211,True.intro⟩ (by decide +kernel)

theorem p12277 : Nat.Prime 12277 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,11,31])
    ⟨p2,p2,p3,p3,p11,p31,True.intro⟩ (by decide +kernel)

theorem p12289 : Nat.Prime 12289 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,3])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,True.intro⟩ (by decide +kernel)

theorem p12433 : Nat.Prime 12433 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,2,3,7,37])
    ⟨p2,p2,p2,p2,p3,p7,p37,True.intro⟩ (by decide +kernel)

theorem p12491 : Nat.Prime 12491 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1249])
    ⟨p2,p5,p1249,True.intro⟩ (by decide +kernel)

theorem p12589 : Nat.Prime 12589 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1049])
    ⟨p2,p2,p3,p1049,True.intro⟩ (by decide +kernel)

theorem p12619 : Nat.Prime 12619 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,701])
    ⟨p2,p3,p3,p701,True.intro⟩ (by decide +kernel)

theorem p12659 : Nat.Prime 12659 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6329])
    ⟨p2,p6329,True.intro⟩ (by decide +kernel)

theorem p12697 : Nat.Prime 12697 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,23,23])
    ⟨p2,p2,p2,p3,p23,p23,True.intro⟩ (by decide +kernel)

theorem p12763 : Nat.Prime 12763 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,709])
    ⟨p2,p3,p3,p709,True.intro⟩ (by decide +kernel)

theorem p12829 : Nat.Prime 12829 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1069])
    ⟨p2,p2,p3,p1069,True.intro⟩ (by decide +kernel)

theorem p12967 : Nat.Prime 12967 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2161])
    ⟨p2,p3,p2161,True.intro⟩ (by decide +kernel)

theorem p13043 : Nat.Prime 13043 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6521])
    ⟨p2,p6521,True.intro⟩ (by decide +kernel)

theorem p13151 : Nat.Prime 13151 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,5,5,263])
    ⟨p2,p5,p5,p263,True.intro⟩ (by decide +kernel)

theorem p13171 : Nat.Prime 13171 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,3,5,439])
    ⟨p2,p3,p5,p439,True.intro⟩ (by decide +kernel)

theorem p13259 : Nat.Prime 13259 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,7,947])
    ⟨p2,p7,p947,True.intro⟩ (by decide +kernel)

theorem p13421 : Nat.Prime 13421 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,5,11,61])
    ⟨p2,p2,p5,p11,p61,True.intro⟩ (by decide +kernel)

theorem p13619 : Nat.Prime 13619 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,11,619])
    ⟨p2,p11,p619,True.intro⟩ (by decide +kernel)

theorem p13693 : Nat.Prime 13693 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,7,163])
    ⟨p2,p2,p3,p7,p163,True.intro⟩ (by decide +kernel)

theorem p13757 : Nat.Prime 13757 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,19,181])
    ⟨p2,p2,p19,p181,True.intro⟩ (by decide +kernel)

theorem p13763 : Nat.Prime 13763 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,983])
    ⟨p2,p7,p983,True.intro⟩ (by decide +kernel)

theorem p13781 : Nat.Prime 13781 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,5,13,53])
    ⟨p2,p2,p5,p13,p53,True.intro⟩ (by decide +kernel)

theorem p13799 : Nat.Prime 13799 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,6899])
    ⟨p2,p6899,True.intro⟩ (by decide +kernel)

theorem p13831 : Nat.Prime 13831 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,5,461])
    ⟨p2,p3,p5,p461,True.intro⟩ (by decide +kernel)

theorem p14087 : Nat.Prime 14087 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7043])
    ⟨p2,p7043,True.intro⟩ (by decide +kernel)

theorem p14243 : Nat.Prime 14243 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7121])
    ⟨p2,p7121,True.intro⟩ (by decide +kernel)

theorem p14389 : Nat.Prime 14389 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,11,109])
    ⟨p2,p2,p3,p11,p109,True.intro⟩ (by decide +kernel)

theorem p14461 : Nat.Prime 14461 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,241])
    ⟨p2,p2,p3,p5,p241,True.intro⟩ (by decide +kernel)

theorem p14591 : Nat.Prime 14591 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,1459])
    ⟨p2,p5,p1459,True.intro⟩ (by decide +kernel)

theorem p14593 : Nat.Prime 14593 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,2,2,3,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p19,True.intro⟩ (by decide +kernel)

theorem p14627 : Nat.Prime 14627 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,71,103])
    ⟨p2,p71,p103,True.intro⟩ (by decide +kernel)

theorem p14717 : Nat.Prime 14717 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,13,283])
    ⟨p2,p2,p13,p283,True.intro⟩ (by decide +kernel)

theorem p15017 : Nat.Prime 15017 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1877])
    ⟨p2,p2,p2,p1877,True.intro⟩ (by decide +kernel)

theorem p15121 : Nat.Prime 15121 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,3,3,3,5,7])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p15187 : Nat.Prime 15187 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,2531])
    ⟨p2,p3,p2531,True.intro⟩ (by decide +kernel)

theorem p15263 : Nat.Prime 15263 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,13,587])
    ⟨p2,p13,p587,True.intro⟩ (by decide +kernel)

theorem p15271 : Nat.Prime 15271 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,3,5,509])
    ⟨p2,p3,p5,p509,True.intro⟩ (by decide +kernel)

theorem p15329 : Nat.Prime 15329 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,479])
    ⟨p2,p2,p2,p2,p2,p479,True.intro⟩ (by decide +kernel)

theorem p15461 : Nat.Prime 15461 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,773])
    ⟨p2,p2,p5,p773,True.intro⟩ (by decide +kernel)

theorem p15569 : Nat.Prime 15569 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,7,139])
    ⟨p2,p2,p2,p2,p7,p139,True.intro⟩ (by decide +kernel)

theorem p15581 : Nat.Prime 15581 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,19,41])
    ⟨p2,p2,p5,p19,p41,True.intro⟩ (by decide +kernel)

theorem p15679 : Nat.Prime 15679 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,3,3,13,67])
    ⟨p2,p3,p3,p13,p67,True.intro⟩ (by decide +kernel)

theorem p15683 : Nat.Prime 15683 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7841])
    ⟨p2,p7841,True.intro⟩ (by decide +kernel)

theorem p15923 : Nat.Prime 15923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,19,419])
    ⟨p2,p19,p419,True.intro⟩ (by decide +kernel)

theorem p16033 : Nat.Prime 16033 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,3,167])
    ⟨p2,p2,p2,p2,p2,p3,p167,True.intro⟩ (by decide +kernel)

theorem p16063 : Nat.Prime 16063 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,2677])
    ⟨p2,p3,p2677,True.intro⟩ (by decide +kernel)

theorem p16127 : Nat.Prime 16127 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,733])
    ⟨p2,p11,p733,True.intro⟩ (by decide +kernel)

theorem p16217 : Nat.Prime 16217 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2027])
    ⟨p2,p2,p2,p2027,True.intro⟩ (by decide +kernel)

theorem p16633 : Nat.Prime 16633 :=
  prime_packet (g:=15) (width:=16) (qs:=[2,2,2,3,3,3,7,11])
    ⟨p2,p2,p2,p3,p3,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p16703 : Nat.Prime 16703 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,1193])
    ⟨p2,p7,p1193,True.intro⟩ (by decide +kernel)

theorem p16747 : Nat.Prime 16747 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,2791])
    ⟨p2,p3,p2791,True.intro⟩ (by decide +kernel)

theorem p16787 : Nat.Prime 16787 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,11,109])
    ⟨p2,p7,p11,p109,True.intro⟩ (by decide +kernel)

theorem p16963 : Nat.Prime 16963 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,11,257])
    ⟨p2,p3,p11,p257,True.intro⟩ (by decide +kernel)

theorem p17053 : Nat.Prime 17053 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,7,29])
    ⟨p2,p2,p3,p7,p7,p29,True.intro⟩ (by decide +kernel)

theorem p17159 : Nat.Prime 17159 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,23,373])
    ⟨p2,p23,p373,True.intro⟩ (by decide +kernel)

theorem p17293 : Nat.Prime 17293 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,11,131])
    ⟨p2,p2,p3,p11,p131,True.intro⟩ (by decide +kernel)

theorem p17551 : Nat.Prime 17551 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,5,5,13])
    ⟨p2,p3,p3,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p17581 : Nat.Prime 17581 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,3,5,293])
    ⟨p2,p2,p3,p5,p293,True.intro⟩ (by decide +kernel)

theorem p17597 : Nat.Prime 17597 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,53,83])
    ⟨p2,p2,p53,p83,True.intro⟩ (by decide +kernel)

theorem p18041 : Nat.Prime 18041 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,11,41])
    ⟨p2,p2,p2,p5,p11,p41,True.intro⟩ (by decide +kernel)

theorem p18097 : Nat.Prime 18097 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,13,29])
    ⟨p2,p2,p2,p2,p3,p13,p29,True.intro⟩ (by decide +kernel)

theorem p18199 : Nat.Prime 18199 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,3,3,337])
    ⟨p2,p3,p3,p3,p337,True.intro⟩ (by decide +kernel)

theorem p18229 : Nat.Prime 18229 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,7,31])
    ⟨p2,p2,p3,p7,p7,p31,True.intro⟩ (by decide +kernel)

theorem p18301 : Nat.Prime 18301 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,5,5,61])
    ⟨p2,p2,p3,p5,p5,p61,True.intro⟩ (by decide +kernel)

theorem p18413 : Nat.Prime 18413 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4603])
    ⟨p2,p2,p4603,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory

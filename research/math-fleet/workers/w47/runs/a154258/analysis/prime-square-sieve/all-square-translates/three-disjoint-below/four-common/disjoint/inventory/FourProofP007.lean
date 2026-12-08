import FourSetWitness
import FourProofP000
import FourProofP003
import FourProofP002
import FourProofP005
import FourProofP001
import FourProofP004
import FourProofP006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p18713 : Nat.Prime 18713 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2339])
    ⟨p2,p2,p2,p2339,True.intro⟩ (by decide +kernel)

theorem p18731 : Nat.Prime 18731 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,1873])
    ⟨p2,p5,p1873,True.intro⟩ (by decide +kernel)

theorem p18743 : Nat.Prime 18743 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,9371])
    ⟨p2,p9371,True.intro⟩ (by decide +kernel)

theorem p18803 : Nat.Prime 18803 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,17,79])
    ⟨p2,p7,p17,p79,True.intro⟩ (by decide +kernel)

theorem p18911 : Nat.Prime 18911 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,5,31,61])
    ⟨p2,p5,p31,p61,True.intro⟩ (by decide +kernel)

theorem p18947 : Nat.Prime 18947 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,9473])
    ⟨p2,p9473,True.intro⟩ (by decide +kernel)

theorem p19031 : Nat.Prime 19031 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,11,173])
    ⟨p2,p5,p11,p173,True.intro⟩ (by decide +kernel)

theorem p19319 : Nat.Prime 19319 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,13,743])
    ⟨p2,p13,p743,True.intro⟩ (by decide +kernel)

theorem p19477 : Nat.Prime 19477 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,541])
    ⟨p2,p2,p3,p3,p541,True.intro⟩ (by decide +kernel)

theorem p19553 : Nat.Prime 19553 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,13,47])
    ⟨p2,p2,p2,p2,p2,p13,p47,True.intro⟩ (by decide +kernel)

theorem p19571 : Nat.Prime 19571 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,19,103])
    ⟨p2,p5,p19,p103,True.intro⟩ (by decide +kernel)

theorem p19577 : Nat.Prime 19577 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2447])
    ⟨p2,p2,p2,p2447,True.intro⟩ (by decide +kernel)

theorem p19843 : Nat.Prime 19843 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,3,3307])
    ⟨p2,p3,p3307,True.intro⟩ (by decide +kernel)

theorem p19961 : Nat.Prime 19961 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,5,499])
    ⟨p2,p2,p2,p5,p499,True.intro⟩ (by decide +kernel)

theorem p20051 : Nat.Prime 20051 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,5,401])
    ⟨p2,p5,p5,p401,True.intro⟩ (by decide +kernel)

theorem p20123 : Nat.Prime 20123 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10061])
    ⟨p2,p10061,True.intro⟩ (by decide +kernel)

theorem p20411 : Nat.Prime 20411 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,13,157])
    ⟨p2,p5,p13,p157,True.intro⟩ (by decide +kernel)

theorem p20507 : Nat.Prime 20507 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10253])
    ⟨p2,p10253,True.intro⟩ (by decide +kernel)

theorem p20759 : Nat.Prime 20759 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,97,107])
    ⟨p2,p97,p107,True.intro⟩ (by decide +kernel)

theorem p21019 : Nat.Prime 21019 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,31,113])
    ⟨p2,p3,p31,p113,True.intro⟩ (by decide +kernel)

theorem p21221 : Nat.Prime 21221 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1061])
    ⟨p2,p2,p5,p1061,True.intro⟩ (by decide +kernel)

theorem p21397 : Nat.Prime 21397 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1783])
    ⟨p2,p2,p3,p1783,True.intro⟩ (by decide +kernel)

theorem p21577 : Nat.Prime 21577 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,29,31])
    ⟨p2,p2,p2,p3,p29,p31,True.intro⟩ (by decide +kernel)

theorem p21613 : Nat.Prime 21613 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1801])
    ⟨p2,p2,p3,p1801,True.intro⟩ (by decide +kernel)

theorem p21647 : Nat.Prime 21647 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,79,137])
    ⟨p2,p79,p137,True.intro⟩ (by decide +kernel)

theorem p22013 : Nat.Prime 22013 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5503])
    ⟨p2,p2,p5503,True.intro⟩ (by decide +kernel)

theorem p22171 : Nat.Prime 22171 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,739])
    ⟨p2,p3,p5,p739,True.intro⟩ (by decide +kernel)

theorem p22193 : Nat.Prime 22193 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,19,73])
    ⟨p2,p2,p2,p2,p19,p73,True.intro⟩ (by decide +kernel)

theorem p22259 : Nat.Prime 22259 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,31,359])
    ⟨p2,p31,p359,True.intro⟩ (by decide +kernel)

theorem p22447 : Nat.Prime 22447 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,29,43])
    ⟨p2,p3,p3,p29,p43,True.intro⟩ (by decide +kernel)

theorem p22709 : Nat.Prime 22709 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,811])
    ⟨p2,p2,p7,p811,True.intro⟩ (by decide +kernel)

theorem p22717 : Nat.Prime 22717 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,631])
    ⟨p2,p2,p3,p3,p631,True.intro⟩ (by decide +kernel)

theorem p22787 : Nat.Prime 22787 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11393])
    ⟨p2,p11393,True.intro⟩ (by decide +kernel)

theorem p22943 : Nat.Prime 22943 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11471])
    ⟨p2,p11471,True.intro⟩ (by decide +kernel)

theorem p22973 : Nat.Prime 22973 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5743])
    ⟨p2,p2,p5743,True.intro⟩ (by decide +kernel)

theorem p23473 : Nat.Prime 23473 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,163])
    ⟨p2,p2,p2,p2,p3,p3,p163,True.intro⟩ (by decide +kernel)

theorem p23593 : Nat.Prime 23593 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,983])
    ⟨p2,p2,p2,p3,p983,True.intro⟩ (by decide +kernel)

theorem p23663 : Nat.Prime 23663 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11831])
    ⟨p2,p11831,True.intro⟩ (by decide +kernel)

theorem p24413 : Nat.Prime 24413 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,17,359])
    ⟨p2,p2,p17,p359,True.intro⟩ (by decide +kernel)

theorem p24439 : Nat.Prime 24439 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,4073])
    ⟨p2,p3,p4073,True.intro⟩ (by decide +kernel)

theorem p24509 : Nat.Prime 24509 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,557])
    ⟨p2,p2,p11,p557,True.intro⟩ (by decide +kernel)

theorem p24593 : Nat.Prime 24593 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,29,53])
    ⟨p2,p2,p2,p2,p29,p53,True.intro⟩ (by decide +kernel)

theorem p24709 : Nat.Prime 24709 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,29,71])
    ⟨p2,p2,p3,p29,p71,True.intro⟩ (by decide +kernel)

theorem p26251 : Nat.Prime 26251 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,5,5,5,7])
    ⟨p2,p3,p5,p5,p5,p5,p7,True.intro⟩ (by decide +kernel)

theorem p26407 : Nat.Prime 26407 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,3,3,163])
    ⟨p2,p3,p3,p3,p3,p163,True.intro⟩ (by decide +kernel)

theorem p26513 : Nat.Prime 26513 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1657])
    ⟨p2,p2,p2,p2,p1657,True.intro⟩ (by decide +kernel)

theorem p26561 : Nat.Prime 26561 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,5,83])
    ⟨p2,p2,p2,p2,p2,p2,p5,p83,True.intro⟩ (by decide +kernel)

theorem p26731 : Nat.Prime 26731 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,3,3,5,11])
    ⟨p2,p3,p3,p3,p3,p3,p5,p11,True.intro⟩ (by decide +kernel)

theorem p26921 : Nat.Prime 26921 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,5,673])
    ⟨p2,p2,p2,p5,p673,True.intro⟩ (by decide +kernel)

theorem p26987 : Nat.Prime 26987 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,103,131])
    ⟨p2,p103,p131,True.intro⟩ (by decide +kernel)

theorem p27061 : Nat.Prime 27061 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,11,41])
    ⟨p2,p2,p3,p5,p11,p41,True.intro⟩ (by decide +kernel)

theorem p27067 : Nat.Prime 27067 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,13,347])
    ⟨p2,p3,p13,p347,True.intro⟩ (by decide +kernel)

theorem p27143 : Nat.Prime 27143 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,41,331])
    ⟨p2,p41,p331,True.intro⟩ (by decide +kernel)

theorem p27527 : Nat.Prime 27527 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13763])
    ⟨p2,p13763,True.intro⟩ (by decide +kernel)

theorem p27551 : Nat.Prime 27551 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,5,5,19,29])
    ⟨p2,p5,p5,p19,p29,True.intro⟩ (by decide +kernel)

theorem p27749 : Nat.Prime 27749 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,7,991])
    ⟨p2,p2,p7,p991,True.intro⟩ (by decide +kernel)

theorem p27883 : Nat.Prime 27883 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1549])
    ⟨p2,p3,p3,p1549,True.intro⟩ (by decide +kernel)

theorem p27983 : Nat.Prime 27983 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,17,823])
    ⟨p2,p17,p823,True.intro⟩ (by decide +kernel)

theorem p27997 : Nat.Prime 27997 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,2333])
    ⟨p2,p2,p3,p2333,True.intro⟩ (by decide +kernel)

theorem p28411 : Nat.Prime 28411 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,947])
    ⟨p2,p3,p5,p947,True.intro⟩ (by decide +kernel)

theorem p28493 : Nat.Prime 28493 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,17,419])
    ⟨p2,p2,p17,p419,True.intro⟩ (by decide +kernel)

theorem p28559 : Nat.Prime 28559 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,109,131])
    ⟨p2,p109,p131,True.intro⟩ (by decide +kernel)

theorem p28669 : Nat.Prime 28669 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,2389])
    ⟨p2,p2,p3,p2389,True.intro⟩ (by decide +kernel)

theorem p28961 : Nat.Prime 28961 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,5,181])
    ⟨p2,p2,p2,p2,p2,p5,p181,True.intro⟩ (by decide +kernel)

theorem p29059 : Nat.Prime 29059 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,29,167])
    ⟨p2,p3,p29,p167,True.intro⟩ (by decide +kernel)

theorem p29453 : Nat.Prime 29453 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,37,199])
    ⟨p2,p2,p37,p199,True.intro⟩ (by decide +kernel)

theorem p29917 : Nat.Prime 29917 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,3,277])
    ⟨p2,p2,p3,p3,p3,p277,True.intro⟩ (by decide +kernel)

theorem p29927 : Nat.Prime 29927 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13,1151])
    ⟨p2,p13,p1151,True.intro⟩ (by decide +kernel)

theorem p30011 : Nat.Prime 30011 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,3001])
    ⟨p2,p5,p3001,True.intro⟩ (by decide +kernel)

theorem p30431 : Nat.Prime 30431 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,17,179])
    ⟨p2,p5,p17,p179,True.intro⟩ (by decide +kernel)

theorem p30671 : Nat.Prime 30671 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,3067])
    ⟨p2,p5,p3067,True.intro⟩ (by decide +kernel)

theorem p30941 : Nat.Prime 30941 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,7,13,17])
    ⟨p2,p2,p5,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p30983 : Nat.Prime 30983 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,2213])
    ⟨p2,p7,p2213,True.intro⟩ (by decide +kernel)

theorem p31019 : Nat.Prime 31019 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13,1193])
    ⟨p2,p13,p1193,True.intro⟩ (by decide +kernel)

theorem p31123 : Nat.Prime 31123 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,7,13,19])
    ⟨p2,p3,p3,p7,p13,p19,True.intro⟩ (by decide +kernel)

theorem p31139 : Nat.Prime 31139 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,15569])
    ⟨p2,p15569,True.intro⟩ (by decide +kernel)

theorem p32027 : Nat.Prime 32027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,67,239])
    ⟨p2,p67,p239,True.intro⟩ (by decide +kernel)

theorem p32099 : Nat.Prime 32099 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,1459])
    ⟨p2,p11,p1459,True.intro⟩ (by decide +kernel)

theorem p32203 : Nat.Prime 32203 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,1789])
    ⟨p2,p3,p3,p1789,True.intro⟩ (by decide +kernel)

theorem p32377 : Nat.Prime 32377 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,19,71])
    ⟨p2,p2,p2,p3,p19,p71,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory

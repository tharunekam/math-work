import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P007
import Adj3200001X3220000P014
import Adj3200001X3220000P003
import Adj3200001X3220000P004
import Adj3200001X3220000P001
import Adj3200001X3220000P002
import Adj3200001X3220000P005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p22543 : Nat.Prime 22543 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,17,17])
    ⟨p2,p3,p13,p17,p17,True.intro⟩ (by decide +kernel)

theorem p22571 : Nat.Prime 22571 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,37,61])
    ⟨p2,p5,p37,p61,True.intro⟩ (by decide +kernel)

theorem p22573 : Nat.Prime 22573 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,3,11,19])
    ⟨p2,p2,p3,p3,p3,p11,p19,True.intro⟩ (by decide +kernel)

theorem p22613 : Nat.Prime 22613 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5653])
    ⟨p2,p2,p5653,True.intro⟩ (by decide +kernel)

theorem p22619 : Nat.Prime 22619 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,43,263])
    ⟨p2,p43,p263,True.intro⟩ (by decide +kernel)

theorem p22621 : Nat.Prime 22621 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,13,29])
    ⟨p2,p2,p3,p5,p13,p29,True.intro⟩ (by decide +kernel)

theorem p22639 : Nat.Prime 22639 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,7,7,7,11])
    ⟨p2,p3,p7,p7,p7,p11,True.intro⟩ (by decide +kernel)

theorem p22643 : Nat.Prime 22643 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11321])
    ⟨p2,p11321,True.intro⟩ (by decide +kernel)

theorem p22651 : Nat.Prime 22651 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,5,151])
    ⟨p2,p3,p5,p5,p151,True.intro⟩ (by decide +kernel)

theorem p22691 : Nat.Prime 22691 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,2269])
    ⟨p2,p5,p2269,True.intro⟩ (by decide +kernel)

theorem p22697 : Nat.Prime 22697 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2837])
    ⟨p2,p2,p2,p2837,True.intro⟩ (by decide +kernel)

theorem p22699 : Nat.Prime 22699 :=
  prime_packet (g:=12) (width:=16) (qs:=[2,3,3,13,97])
    ⟨p2,p3,p3,p13,p97,True.intro⟩ (by decide +kernel)

theorem p22709 : Nat.Prime 22709 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,811])
    ⟨p2,p2,p7,p811,True.intro⟩ (by decide +kernel)

theorem p22717 : Nat.Prime 22717 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,631])
    ⟨p2,p2,p3,p3,p631,True.intro⟩ (by decide +kernel)

theorem p22721 : Nat.Prime 22721 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,5,71])
    ⟨p2,p2,p2,p2,p2,p2,p5,p71,True.intro⟩ (by decide +kernel)

theorem p22727 : Nat.Prime 22727 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11,1033])
    ⟨p2,p11,p1033,True.intro⟩ (by decide +kernel)

theorem p22739 : Nat.Prime 22739 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11369])
    ⟨p2,p11369,True.intro⟩ (by decide +kernel)

theorem p22741 : Nat.Prime 22741 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,5,379])
    ⟨p2,p2,p3,p5,p379,True.intro⟩ (by decide +kernel)

theorem p22769 : Nat.Prime 22769 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1423])
    ⟨p2,p2,p2,p2,p1423,True.intro⟩ (by decide +kernel)

theorem p22777 : Nat.Prime 22777 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,13,73])
    ⟨p2,p2,p2,p3,p13,p73,True.intro⟩ (by decide +kernel)

theorem p22783 : Nat.Prime 22783 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3797])
    ⟨p2,p3,p3797,True.intro⟩ (by decide +kernel)

theorem p22787 : Nat.Prime 22787 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11393])
    ⟨p2,p11393,True.intro⟩ (by decide +kernel)

theorem p22807 : Nat.Prime 22807 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,7,181])
    ⟨p2,p3,p3,p7,p181,True.intro⟩ (by decide +kernel)

theorem p22817 : Nat.Prime 22817 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,23,31])
    ⟨p2,p2,p2,p2,p2,p23,p31,True.intro⟩ (by decide +kernel)

theorem p22859 : Nat.Prime 22859 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,1039])
    ⟨p2,p11,p1039,True.intro⟩ (by decide +kernel)

theorem p22861 : Nat.Prime 22861 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,5,127])
    ⟨p2,p2,p3,p3,p5,p127,True.intro⟩ (by decide +kernel)

theorem p22871 : Nat.Prime 22871 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,2287])
    ⟨p2,p5,p2287,True.intro⟩ (by decide +kernel)

theorem p22877 : Nat.Prime 22877 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,19,43])
    ⟨p2,p2,p7,p19,p43,True.intro⟩ (by decide +kernel)

theorem p22907 : Nat.Prime 22907 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13,881])
    ⟨p2,p13,p881,True.intro⟩ (by decide +kernel)

theorem p22921 : Nat.Prime 22921 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,5,191])
    ⟨p2,p2,p2,p3,p5,p191,True.intro⟩ (by decide +kernel)

theorem p22937 : Nat.Prime 22937 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,47,61])
    ⟨p2,p2,p2,p47,p61,True.intro⟩ (by decide +kernel)

theorem p22943 : Nat.Prime 22943 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11471])
    ⟨p2,p11471,True.intro⟩ (by decide +kernel)

theorem p22961 : Nat.Prime 22961 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,2,5,7,41])
    ⟨p2,p2,p2,p2,p5,p7,p41,True.intro⟩ (by decide +kernel)

theorem p22963 : Nat.Prime 22963 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,43,89])
    ⟨p2,p3,p43,p89,True.intro⟩ (by decide +kernel)

theorem p22973 : Nat.Prime 22973 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5743])
    ⟨p2,p2,p5743,True.intro⟩ (by decide +kernel)

theorem p22993 : Nat.Prime 22993 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,479])
    ⟨p2,p2,p2,p2,p3,p479,True.intro⟩ (by decide +kernel)

theorem p23011 : Nat.Prime 23011 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,5,13,59])
    ⟨p2,p3,p5,p13,p59,True.intro⟩ (by decide +kernel)

theorem p23029 : Nat.Prime 23029 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,19,101])
    ⟨p2,p2,p3,p19,p101,True.intro⟩ (by decide +kernel)

theorem p23039 : Nat.Prime 23039 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,11519])
    ⟨p2,p11519,True.intro⟩ (by decide +kernel)

theorem p23053 : Nat.Prime 23053 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,17,113])
    ⟨p2,p2,p3,p17,p113,True.intro⟩ (by decide +kernel)

theorem p23057 : Nat.Prime 23057 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,11,131])
    ⟨p2,p2,p2,p2,p11,p131,True.intro⟩ (by decide +kernel)

theorem p23071 : Nat.Prime 23071 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,769])
    ⟨p2,p3,p5,p769,True.intro⟩ (by decide +kernel)

theorem p23081 : Nat.Prime 23081 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,577])
    ⟨p2,p2,p2,p5,p577,True.intro⟩ (by decide +kernel)

theorem p23087 : Nat.Prime 23087 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,17,97])
    ⟨p2,p7,p17,p97,True.intro⟩ (by decide +kernel)

theorem p23099 : Nat.Prime 23099 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11549])
    ⟨p2,p11549,True.intro⟩ (by decide +kernel)

theorem p23117 : Nat.Prime 23117 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5779])
    ⟨p2,p2,p5779,True.intro⟩ (by decide +kernel)

theorem p23143 : Nat.Prime 23143 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,7,19,29])
    ⟨p2,p3,p7,p19,p29,True.intro⟩ (by decide +kernel)

theorem p23173 : Nat.Prime 23173 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,1931])
    ⟨p2,p2,p3,p1931,True.intro⟩ (by decide +kernel)

theorem p23189 : Nat.Prime 23189 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,17,31])
    ⟨p2,p2,p11,p17,p31,True.intro⟩ (by decide +kernel)

theorem p23197 : Nat.Prime 23197 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1933])
    ⟨p2,p2,p3,p1933,True.intro⟩ (by decide +kernel)

theorem p23201 : Nat.Prime 23201 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,5,5,29])
    ⟨p2,p2,p2,p2,p2,p5,p5,p29,True.intro⟩ (by decide +kernel)

theorem p23209 : Nat.Prime 23209 :=
  prime_packet (g:=31) (width:=16) (qs:=[2,2,2,3,967])
    ⟨p2,p2,p2,p3,p967,True.intro⟩ (by decide +kernel)

theorem p23251 : Nat.Prime 23251 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,5,5,31])
    ⟨p2,p3,p5,p5,p5,p31,True.intro⟩ (by decide +kernel)

theorem p23269 : Nat.Prime 23269 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,7,277])
    ⟨p2,p2,p3,p7,p277,True.intro⟩ (by decide +kernel)

theorem p23279 : Nat.Prime 23279 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,103,113])
    ⟨p2,p103,p113,True.intro⟩ (by decide +kernel)

theorem p23291 : Nat.Prime 23291 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,17,137])
    ⟨p2,p5,p17,p137,True.intro⟩ (by decide +kernel)

theorem p23293 : Nat.Prime 23293 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,3,647])
    ⟨p2,p2,p3,p3,p647,True.intro⟩ (by decide +kernel)

theorem p23297 : Nat.Prime 23297 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,2,7,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p7,p13,True.intro⟩ (by decide +kernel)

theorem p23311 : Nat.Prime 23311 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,7,37])
    ⟨p2,p3,p3,p5,p7,p37,True.intro⟩ (by decide +kernel)

theorem p23321 : Nat.Prime 23321 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,11,53])
    ⟨p2,p2,p2,p5,p11,p53,True.intro⟩ (by decide +kernel)

theorem p23327 : Nat.Prime 23327 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,107,109])
    ⟨p2,p107,p109,True.intro⟩ (by decide +kernel)

theorem p23333 : Nat.Prime 23333 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,19,307])
    ⟨p2,p2,p19,p307,True.intro⟩ (by decide +kernel)

theorem p23339 : Nat.Prime 23339 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1667])
    ⟨p2,p7,p1667,True.intro⟩ (by decide +kernel)

theorem p23357 : Nat.Prime 23357 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5839])
    ⟨p2,p2,p5839,True.intro⟩ (by decide +kernel)

theorem p23369 : Nat.Prime 23369 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,23,127])
    ⟨p2,p2,p2,p23,p127,True.intro⟩ (by decide +kernel)

theorem p23371 : Nat.Prime 23371 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,19,41])
    ⟨p2,p3,p5,p19,p41,True.intro⟩ (by decide +kernel)

theorem p23417 : Nat.Prime 23417 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2927])
    ⟨p2,p2,p2,p2927,True.intro⟩ (by decide +kernel)

theorem p23447 : Nat.Prime 23447 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,19,617])
    ⟨p2,p19,p617,True.intro⟩ (by decide +kernel)

theorem p23459 : Nat.Prime 23459 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,37,317])
    ⟨p2,p37,p317,True.intro⟩ (by decide +kernel)

theorem p23473 : Nat.Prime 23473 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,163])
    ⟨p2,p2,p2,p2,p3,p3,p163,True.intro⟩ (by decide +kernel)

theorem p23497 : Nat.Prime 23497 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,11,89])
    ⟨p2,p2,p2,p3,p11,p89,True.intro⟩ (by decide +kernel)

theorem p23531 : Nat.Prime 23531 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,13,181])
    ⟨p2,p5,p13,p181,True.intro⟩ (by decide +kernel)

theorem p23537 : Nat.Prime 23537 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1471])
    ⟨p2,p2,p2,p2,p1471,True.intro⟩ (by decide +kernel)

theorem p23539 : Nat.Prime 23539 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3923])
    ⟨p2,p3,p3923,True.intro⟩ (by decide +kernel)

theorem p23549 : Nat.Prime 23549 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,29,29])
    ⟨p2,p2,p7,p29,p29,True.intro⟩ (by decide +kernel)

theorem p23557 : Nat.Prime 23557 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,13,151])
    ⟨p2,p2,p3,p13,p151,True.intro⟩ (by decide +kernel)

theorem p23561 : Nat.Prime 23561 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,19,31])
    ⟨p2,p2,p2,p5,p19,p31,True.intro⟩ (by decide +kernel)

theorem p23563 : Nat.Prime 23563 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,7,11,17])
    ⟨p2,p3,p3,p7,p11,p17,True.intro⟩ (by decide +kernel)

theorem p23567 : Nat.Prime 23567 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11783])
    ⟨p2,p11783,True.intro⟩ (by decide +kernel)

theorem p23581 : Nat.Prime 23581 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,5,131])
    ⟨p2,p2,p3,p3,p5,p131,True.intro⟩ (by decide +kernel)

theorem p23593 : Nat.Prime 23593 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,983])
    ⟨p2,p2,p2,p3,p983,True.intro⟩ (by decide +kernel)

theorem p23599 : Nat.Prime 23599 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,19,23])
    ⟨p2,p3,p3,p3,p19,p23,True.intro⟩ (by decide +kernel)

theorem p23603 : Nat.Prime 23603 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11801])
    ⟨p2,p11801,True.intro⟩ (by decide +kernel)

theorem p23609 : Nat.Prime 23609 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,13,227])
    ⟨p2,p2,p2,p13,p227,True.intro⟩ (by decide +kernel)

theorem p23623 : Nat.Prime 23623 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,31,127])
    ⟨p2,p3,p31,p127,True.intro⟩ (by decide +kernel)

theorem p23627 : Nat.Prime 23627 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11813])
    ⟨p2,p11813,True.intro⟩ (by decide +kernel)

theorem p23629 : Nat.Prime 23629 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,11,179])
    ⟨p2,p2,p3,p11,p179,True.intro⟩ (by decide +kernel)

theorem p23669 : Nat.Prime 23669 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,61,97])
    ⟨p2,p2,p61,p97,True.intro⟩ (by decide +kernel)

theorem p23689 : Nat.Prime 23689 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,3,7,47])
    ⟨p2,p2,p2,p3,p3,p7,p47,True.intro⟩ (by decide +kernel)

theorem p23741 : Nat.Prime 23741 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1187])
    ⟨p2,p2,p5,p1187,True.intro⟩ (by decide +kernel)

theorem p23747 : Nat.Prime 23747 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,31,383])
    ⟨p2,p31,p383,True.intro⟩ (by decide +kernel)

theorem p23753 : Nat.Prime 23753 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2969])
    ⟨p2,p2,p2,p2969,True.intro⟩ (by decide +kernel)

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
end A154258.AdjacentEight.Adj3200001X3220000

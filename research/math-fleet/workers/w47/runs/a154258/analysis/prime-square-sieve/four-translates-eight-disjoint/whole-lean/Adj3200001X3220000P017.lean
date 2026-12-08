import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P009
import Adj3200001X3220000P003
import Adj3200001X3220000P001
import Adj3200001X3220000P005
import Adj3200001X3220000P002
import Adj3200001X3220000P010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p14401 : Nat.Prime 14401 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,3,3,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p5,True.intro⟩ (by decide +kernel)

theorem p14407 : Nat.Prime 14407 :=
  prime_packet (g:=19) (width:=15) (qs:=[2,3,7,7,7,7])
    ⟨p2,p3,p7,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p14411 : Nat.Prime 14411 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,11,131])
    ⟨p2,p5,p11,p131,True.intro⟩ (by decide +kernel)

theorem p14419 : Nat.Prime 14419 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,3,89])
    ⟨p2,p3,p3,p3,p3,p89,True.intro⟩ (by decide +kernel)

theorem p14423 : Nat.Prime 14423 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7211])
    ⟨p2,p7211,True.intro⟩ (by decide +kernel)

theorem p14431 : Nat.Prime 14431 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,13,37])
    ⟨p2,p3,p5,p13,p37,True.intro⟩ (by decide +kernel)

theorem p14437 : Nat.Prime 14437 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,3,401])
    ⟨p2,p2,p3,p3,p401,True.intro⟩ (by decide +kernel)

theorem p14449 : Nat.Prime 14449 :=
  prime_packet (g:=22) (width:=15) (qs:=[2,2,2,2,3,7,43])
    ⟨p2,p2,p2,p2,p3,p7,p43,True.intro⟩ (by decide +kernel)

theorem p14479 : Nat.Prime 14479 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,19,127])
    ⟨p2,p3,p19,p127,True.intro⟩ (by decide +kernel)

theorem p14503 : Nat.Prime 14503 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2417])
    ⟨p2,p3,p2417,True.intro⟩ (by decide +kernel)

theorem p14519 : Nat.Prime 14519 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,7,17,61])
    ⟨p2,p7,p17,p61,True.intro⟩ (by decide +kernel)

theorem p14533 : Nat.Prime 14533 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,7,173])
    ⟨p2,p2,p3,p7,p173,True.intro⟩ (by decide +kernel)

theorem p14537 : Nat.Prime 14537 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,23,79])
    ⟨p2,p2,p2,p23,p79,True.intro⟩ (by decide +kernel)

theorem p14543 : Nat.Prime 14543 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,661])
    ⟨p2,p11,p661,True.intro⟩ (by decide +kernel)

theorem p14549 : Nat.Prime 14549 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3637])
    ⟨p2,p2,p3637,True.intro⟩ (by decide +kernel)

theorem p14551 : Nat.Prime 14551 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,5,97])
    ⟨p2,p3,p5,p5,p97,True.intro⟩ (by decide +kernel)

theorem p14557 : Nat.Prime 14557 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1213])
    ⟨p2,p2,p3,p1213,True.intro⟩ (by decide +kernel)

theorem p14561 : Nat.Prime 14561 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,2,2,2,5,7,13])
    ⟨p2,p2,p2,p2,p2,p5,p7,p13,True.intro⟩ (by decide +kernel)

theorem p14563 : Nat.Prime 14563 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,809])
    ⟨p2,p3,p3,p809,True.intro⟩ (by decide +kernel)

theorem p14593 : Nat.Prime 14593 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,2,2,3,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p19,True.intro⟩ (by decide +kernel)

theorem p14621 : Nat.Prime 14621 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,17,43])
    ⟨p2,p2,p5,p17,p43,True.intro⟩ (by decide +kernel)

theorem p14627 : Nat.Prime 14627 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,71,103])
    ⟨p2,p71,p103,True.intro⟩ (by decide +kernel)

theorem p14629 : Nat.Prime 14629 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,23,53])
    ⟨p2,p2,p3,p23,p53,True.intro⟩ (by decide +kernel)

theorem p14633 : Nat.Prime 14633 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,31,59])
    ⟨p2,p2,p2,p31,p59,True.intro⟩ (by decide +kernel)

theorem p14653 : Nat.Prime 14653 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,11,37])
    ⟨p2,p2,p3,p3,p11,p37,True.intro⟩ (by decide +kernel)

theorem p14657 : Nat.Prime 14657 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,229])
    ⟨p2,p2,p2,p2,p2,p2,p229,True.intro⟩ (by decide +kernel)

theorem p14669 : Nat.Prime 14669 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,19,193])
    ⟨p2,p2,p19,p193,True.intro⟩ (by decide +kernel)

theorem p14683 : Nat.Prime 14683 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2447])
    ⟨p2,p3,p2447,True.intro⟩ (by decide +kernel)

theorem p14699 : Nat.Prime 14699 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7349])
    ⟨p2,p7349,True.intro⟩ (by decide +kernel)

theorem p14713 : Nat.Prime 14713 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,613])
    ⟨p2,p2,p2,p3,p613,True.intro⟩ (by decide +kernel)

theorem p14717 : Nat.Prime 14717 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,13,283])
    ⟨p2,p2,p13,p283,True.intro⟩ (by decide +kernel)

theorem p14737 : Nat.Prime 14737 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,2,3,307])
    ⟨p2,p2,p2,p2,p3,p307,True.intro⟩ (by decide +kernel)

theorem p14741 : Nat.Prime 14741 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,11,67])
    ⟨p2,p2,p5,p11,p67,True.intro⟩ (by decide +kernel)

theorem p14747 : Nat.Prime 14747 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,73,101])
    ⟨p2,p73,p101,True.intro⟩ (by decide +kernel)

theorem p14753 : Nat.Prime 14753 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,461])
    ⟨p2,p2,p2,p2,p2,p461,True.intro⟩ (by decide +kernel)

theorem p14759 : Nat.Prime 14759 :=
  prime_packet (g:=17) (width:=15) (qs:=[2,47,157])
    ⟨p2,p47,p157,True.intro⟩ (by decide +kernel)

theorem p14767 : Nat.Prime 14767 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,23,107])
    ⟨p2,p3,p23,p107,True.intro⟩ (by decide +kernel)

theorem p14771 : Nat.Prime 14771 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,7,211])
    ⟨p2,p5,p7,p211,True.intro⟩ (by decide +kernel)

theorem p14779 : Nat.Prime 14779 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,821])
    ⟨p2,p3,p3,p821,True.intro⟩ (by decide +kernel)

theorem p14783 : Nat.Prime 14783 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,19,389])
    ⟨p2,p19,p389,True.intro⟩ (by decide +kernel)

theorem p14797 : Nat.Prime 14797 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,137])
    ⟨p2,p2,p3,p3,p3,p137,True.intro⟩ (by decide +kernel)

theorem p14813 : Nat.Prime 14813 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,7,23,23])
    ⟨p2,p2,p7,p23,p23,True.intro⟩ (by decide +kernel)

theorem p14821 : Nat.Prime 14821 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,13,19])
    ⟨p2,p2,p3,p5,p13,p19,True.intro⟩ (by decide +kernel)

theorem p14827 : Nat.Prime 14827 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,7,353])
    ⟨p2,p3,p7,p353,True.intro⟩ (by decide +kernel)

theorem p14831 : Nat.Prime 14831 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,1483])
    ⟨p2,p5,p1483,True.intro⟩ (by decide +kernel)

theorem p14843 : Nat.Prime 14843 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,41,181])
    ⟨p2,p41,p181,True.intro⟩ (by decide +kernel)

theorem p14851 : Nat.Prime 14851 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,5,5,11])
    ⟨p2,p3,p3,p3,p5,p5,p11,True.intro⟩ (by decide +kernel)

theorem p14867 : Nat.Prime 14867 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7433])
    ⟨p2,p7433,True.intro⟩ (by decide +kernel)

theorem p14869 : Nat.Prime 14869 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,7,59])
    ⟨p2,p2,p3,p3,p7,p59,True.intro⟩ (by decide +kernel)

theorem p14879 : Nat.Prime 14879 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,43,173])
    ⟨p2,p43,p173,True.intro⟩ (by decide +kernel)

theorem p14887 : Nat.Prime 14887 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,827])
    ⟨p2,p3,p3,p827,True.intro⟩ (by decide +kernel)

theorem p14891 : Nat.Prime 14891 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1489])
    ⟨p2,p5,p1489,True.intro⟩ (by decide +kernel)

theorem p14897 : Nat.Prime 14897 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,7,7,19])
    ⟨p2,p2,p2,p2,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p14923 : Nat.Prime 14923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,829])
    ⟨p2,p3,p3,p829,True.intro⟩ (by decide +kernel)

theorem p14939 : Nat.Prime 14939 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,11,97])
    ⟨p2,p7,p11,p97,True.intro⟩ (by decide +kernel)

theorem p14947 : Nat.Prime 14947 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,47,53])
    ⟨p2,p3,p47,p53,True.intro⟩ (by decide +kernel)

theorem p14951 : Nat.Prime 14951 :=
  prime_packet (g:=19) (width:=15) (qs:=[2,5,5,13,23])
    ⟨p2,p5,p5,p13,p23,True.intro⟩ (by decide +kernel)

theorem p14957 : Nat.Prime 14957 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3739])
    ⟨p2,p2,p3739,True.intro⟩ (by decide +kernel)

theorem p14969 : Nat.Prime 14969 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1871])
    ⟨p2,p2,p2,p1871,True.intro⟩ (by decide +kernel)

theorem p14983 : Nat.Prime 14983 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,11,227])
    ⟨p2,p3,p11,p227,True.intro⟩ (by decide +kernel)

theorem p15013 : Nat.Prime 15013 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,139])
    ⟨p2,p2,p3,p3,p3,p139,True.intro⟩ (by decide +kernel)

theorem p15017 : Nat.Prime 15017 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1877])
    ⟨p2,p2,p2,p1877,True.intro⟩ (by decide +kernel)

theorem p15031 : Nat.Prime 15031 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,5,167])
    ⟨p2,p3,p3,p5,p167,True.intro⟩ (by decide +kernel)

theorem p15053 : Nat.Prime 15053 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,53,71])
    ⟨p2,p2,p53,p71,True.intro⟩ (by decide +kernel)

theorem p15077 : Nat.Prime 15077 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3769])
    ⟨p2,p2,p3769,True.intro⟩ (by decide +kernel)

theorem p15091 : Nat.Prime 15091 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,503])
    ⟨p2,p3,p5,p503,True.intro⟩ (by decide +kernel)

theorem p15101 : Nat.Prime 15101 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,5,151])
    ⟨p2,p2,p5,p5,p151,True.intro⟩ (by decide +kernel)

theorem p15107 : Nat.Prime 15107 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,13,83])
    ⟨p2,p7,p13,p83,True.intro⟩ (by decide +kernel)

theorem p15121 : Nat.Prime 15121 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,3,3,3,5,7])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p15131 : Nat.Prime 15131 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,17,89])
    ⟨p2,p5,p17,p89,True.intro⟩ (by decide +kernel)

theorem p15137 : Nat.Prime 15137 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,11,43])
    ⟨p2,p2,p2,p2,p2,p11,p43,True.intro⟩ (by decide +kernel)

theorem p15139 : Nat.Prime 15139 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,29,29])
    ⟨p2,p3,p3,p29,p29,True.intro⟩ (by decide +kernel)

theorem p15149 : Nat.Prime 15149 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,7,541])
    ⟨p2,p2,p7,p541,True.intro⟩ (by decide +kernel)

theorem p15161 : Nat.Prime 15161 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,379])
    ⟨p2,p2,p2,p5,p379,True.intro⟩ (by decide +kernel)

theorem p15173 : Nat.Prime 15173 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3793])
    ⟨p2,p2,p3793,True.intro⟩ (by decide +kernel)

theorem p15187 : Nat.Prime 15187 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,2531])
    ⟨p2,p3,p2531,True.intro⟩ (by decide +kernel)

theorem p15193 : Nat.Prime 15193 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,211])
    ⟨p2,p2,p2,p3,p3,p211,True.intro⟩ (by decide +kernel)

theorem p15199 : Nat.Prime 15199 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,17,149])
    ⟨p2,p3,p17,p149,True.intro⟩ (by decide +kernel)

theorem p15217 : Nat.Prime 15217 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,2,3,317])
    ⟨p2,p2,p2,p2,p3,p317,True.intro⟩ (by decide +kernel)

theorem p15227 : Nat.Prime 15227 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,23,331])
    ⟨p2,p23,p331,True.intro⟩ (by decide +kernel)

theorem p15233 : Nat.Prime 15233 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,7,17])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p17,True.intro⟩ (by decide +kernel)

theorem p15241 : Nat.Prime 15241 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,3,5,127])
    ⟨p2,p2,p2,p3,p5,p127,True.intro⟩ (by decide +kernel)

theorem p15263 : Nat.Prime 15263 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,13,587])
    ⟨p2,p13,p587,True.intro⟩ (by decide +kernel)

theorem p15269 : Nat.Prime 15269 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,11,347])
    ⟨p2,p2,p11,p347,True.intro⟩ (by decide +kernel)

theorem p15271 : Nat.Prime 15271 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,3,5,509])
    ⟨p2,p3,p5,p509,True.intro⟩ (by decide +kernel)

theorem p15277 : Nat.Prime 15277 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,19,67])
    ⟨p2,p2,p3,p19,p67,True.intro⟩ (by decide +kernel)

theorem p15287 : Nat.Prime 15287 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7643])
    ⟨p2,p7643,True.intro⟩ (by decide +kernel)

theorem p15289 : Nat.Prime 15289 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,3,7,7,13])
    ⟨p2,p2,p2,p3,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p15299 : Nat.Prime 15299 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7649])
    ⟨p2,p7649,True.intro⟩ (by decide +kernel)

theorem p15307 : Nat.Prime 15307 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2551])
    ⟨p2,p3,p2551,True.intro⟩ (by decide +kernel)

theorem p15313 : Nat.Prime 15313 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,3,11,29])
    ⟨p2,p2,p2,p2,p3,p11,p29,True.intro⟩ (by decide +kernel)

theorem p15319 : Nat.Prime 15319 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,23,37])
    ⟨p2,p3,p3,p23,p37,True.intro⟩ (by decide +kernel)

theorem p15329 : Nat.Prime 15329 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,479])
    ⟨p2,p2,p2,p2,p2,p479,True.intro⟩ (by decide +kernel)

theorem p15331 : Nat.Prime 15331 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,7,73])
    ⟨p2,p3,p5,p7,p73,True.intro⟩ (by decide +kernel)

theorem p15349 : Nat.Prime 15349 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1279])
    ⟨p2,p2,p3,p1279,True.intro⟩ (by decide +kernel)

theorem p15359 : Nat.Prime 15359 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,7,1097])
    ⟨p2,p7,p1097,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3220000

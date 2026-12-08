import AllSquareTriples
import TripleFullP000
import TripleFullP005
import TripleFullP002
import TripleFullP003
import TripleFullP001
import TripleFullP004
import TripleFullP010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p15629 : Nat.Prime 15629 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3907])
    ⟨p2,p2,p3907,True.intro⟩ (by decide +kernel)

theorem p15641 : Nat.Prime 15641 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,17,23])
    ⟨p2,p2,p2,p5,p17,p23,True.intro⟩ (by decide +kernel)

theorem p15643 : Nat.Prime 15643 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,3,11,79])
    ⟨p2,p3,p3,p11,p79,True.intro⟩ (by decide +kernel)

theorem p15649 : Nat.Prime 15649 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,3,163])
    ⟨p2,p2,p2,p2,p2,p3,p163,True.intro⟩ (by decide +kernel)

theorem p15661 : Nat.Prime 15661 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,5,29])
    ⟨p2,p2,p3,p3,p3,p5,p29,True.intro⟩ (by decide +kernel)

theorem p15667 : Nat.Prime 15667 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,7,373])
    ⟨p2,p3,p7,p373,True.intro⟩ (by decide +kernel)

theorem p15671 : Nat.Prime 15671 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,5,1567])
    ⟨p2,p5,p1567,True.intro⟩ (by decide +kernel)

theorem p15727 : Nat.Prime 15727 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2621])
    ⟨p2,p3,p2621,True.intro⟩ (by decide +kernel)

theorem p15731 : Nat.Prime 15731 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,11,11,13])
    ⟨p2,p5,p11,p11,p13,True.intro⟩ (by decide +kernel)

theorem p15733 : Nat.Prime 15733 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,3,19,23])
    ⟨p2,p2,p3,p3,p19,p23,True.intro⟩ (by decide +kernel)

theorem p15737 : Nat.Prime 15737 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,281])
    ⟨p2,p2,p2,p7,p281,True.intro⟩ (by decide +kernel)

theorem p15739 : Nat.Prime 15739 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,43,61])
    ⟨p2,p3,p43,p61,True.intro⟩ (by decide +kernel)

theorem p15761 : Nat.Prime 15761 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,5,197])
    ⟨p2,p2,p2,p2,p5,p197,True.intro⟩ (by decide +kernel)

theorem p15773 : Nat.Prime 15773 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3943])
    ⟨p2,p2,p3943,True.intro⟩ (by decide +kernel)

theorem p15787 : Nat.Prime 15787 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,877])
    ⟨p2,p3,p3,p877,True.intro⟩ (by decide +kernel)

theorem p15791 : Nat.Prime 15791 :=
  prime_packet (g:=29) (width:=15) (qs:=[2,5,1579])
    ⟨p2,p5,p1579,True.intro⟩ (by decide +kernel)

theorem p15797 : Nat.Prime 15797 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,11,359])
    ⟨p2,p2,p11,p359,True.intro⟩ (by decide +kernel)

theorem p15809 : Nat.Prime 15809 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,13,19])
    ⟨p2,p2,p2,p2,p2,p2,p13,p19,True.intro⟩ (by decide +kernel)

theorem p15877 : Nat.Prime 15877 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,3,3,3,7,7])
    ⟨p2,p2,p3,p3,p3,p3,p7,p7,True.intro⟩ (by decide +kernel)

theorem p15887 : Nat.Prime 15887 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,13,13,47])
    ⟨p2,p13,p13,p47,True.intro⟩ (by decide +kernel)

theorem p15889 : Nat.Prime 15889 :=
  prime_packet (g:=21) (width:=15) (qs:=[2,2,2,2,3,331])
    ⟨p2,p2,p2,p2,p3,p331,True.intro⟩ (by decide +kernel)

theorem p15901 : Nat.Prime 15901 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,3,5,5,53])
    ⟨p2,p2,p3,p5,p5,p53,True.intro⟩ (by decide +kernel)

theorem p15907 : Nat.Prime 15907 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,11,241])
    ⟨p2,p3,p11,p241,True.intro⟩ (by decide +kernel)

theorem p15919 : Nat.Prime 15919 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,7,379])
    ⟨p2,p3,p7,p379,True.intro⟩ (by decide +kernel)

theorem p15923 : Nat.Prime 15923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,19,419])
    ⟨p2,p19,p419,True.intro⟩ (by decide +kernel)

theorem p15959 : Nat.Prime 15959 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,79,101])
    ⟨p2,p79,p101,True.intro⟩ (by decide +kernel)

theorem p15971 : Nat.Prime 15971 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1597])
    ⟨p2,p5,p1597,True.intro⟩ (by decide +kernel)

theorem p15991 : Nat.Prime 15991 :=
  prime_packet (g:=12) (width:=15) (qs:=[2,3,5,13,41])
    ⟨p2,p3,p5,p13,p41,True.intro⟩ (by decide +kernel)

theorem p16001 : Nat.Prime 16001 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,5,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p16057 : Nat.Prime 16057 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,3,223])
    ⟨p2,p2,p2,p3,p3,p223,True.intro⟩ (by decide +kernel)

theorem p16061 : Nat.Prime 16061 :=
  prime_packet (g:=12) (width:=15) (qs:=[2,2,5,11,73])
    ⟨p2,p2,p5,p11,p73,True.intro⟩ (by decide +kernel)

theorem p16063 : Nat.Prime 16063 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,2677])
    ⟨p2,p3,p2677,True.intro⟩ (by decide +kernel)

theorem p16067 : Nat.Prime 16067 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,29,277])
    ⟨p2,p29,p277,True.intro⟩ (by decide +kernel)

theorem p16069 : Nat.Prime 16069 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,13,103])
    ⟨p2,p2,p3,p13,p103,True.intro⟩ (by decide +kernel)

theorem p16073 : Nat.Prime 16073 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,7,41])
    ⟨p2,p2,p2,p7,p7,p41,True.intro⟩ (by decide +kernel)

theorem p16091 : Nat.Prime 16091 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,5,1609])
    ⟨p2,p5,p1609,True.intro⟩ (by decide +kernel)

theorem p16097 : Nat.Prime 16097 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,503])
    ⟨p2,p2,p2,p2,p2,p503,True.intro⟩ (by decide +kernel)

theorem p16111 : Nat.Prime 16111 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,3,5,179])
    ⟨p2,p3,p3,p5,p179,True.intro⟩ (by decide +kernel)

theorem p16127 : Nat.Prime 16127 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,733])
    ⟨p2,p11,p733,True.intro⟩ (by decide +kernel)

theorem p16139 : Nat.Prime 16139 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,8069])
    ⟨p2,p8069,True.intro⟩ (by decide +kernel)

theorem p16141 : Nat.Prime 16141 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,5,269])
    ⟨p2,p2,p3,p5,p269,True.intro⟩ (by decide +kernel)

theorem p16187 : Nat.Prime 16187 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,8093])
    ⟨p2,p8093,True.intro⟩ (by decide +kernel)

theorem p16193 : Nat.Prime 16193 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,11,23])
    ⟨p2,p2,p2,p2,p2,p2,p11,p23,True.intro⟩ (by decide +kernel)

theorem p16217 : Nat.Prime 16217 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2027])
    ⟨p2,p2,p2,p2027,True.intro⟩ (by decide +kernel)

theorem p16223 : Nat.Prime 16223 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,8111])
    ⟨p2,p8111,True.intro⟩ (by decide +kernel)

theorem p16231 : Nat.Prime 16231 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,541])
    ⟨p2,p3,p5,p541,True.intro⟩ (by decide +kernel)

theorem p16267 : Nat.Prime 16267 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2711])
    ⟨p2,p3,p2711,True.intro⟩ (by decide +kernel)

theorem p16273 : Nat.Prime 16273 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,3,113])
    ⟨p2,p2,p2,p2,p3,p3,p113,True.intro⟩ (by decide +kernel)

theorem p16333 : Nat.Prime 16333 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1361])
    ⟨p2,p2,p3,p1361,True.intro⟩ (by decide +kernel)

theorem p16339 : Nat.Prime 16339 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,7,389])
    ⟨p2,p3,p7,p389,True.intro⟩ (by decide +kernel)

theorem p16349 : Nat.Prime 16349 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,61,67])
    ⟨p2,p2,p61,p67,True.intro⟩ (by decide +kernel)

theorem p16361 : Nat.Prime 16361 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,409])
    ⟨p2,p2,p2,p5,p409,True.intro⟩ (by decide +kernel)

theorem p16363 : Nat.Prime 16363 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,3,101])
    ⟨p2,p3,p3,p3,p3,p101,True.intro⟩ (by decide +kernel)

theorem p16381 : Nat.Prime 16381 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,5,7,13])
    ⟨p2,p2,p3,p3,p5,p7,p13,True.intro⟩ (by decide +kernel)

theorem p16411 : Nat.Prime 16411 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,547])
    ⟨p2,p3,p5,p547,True.intro⟩ (by decide +kernel)

theorem p16421 : Nat.Prime 16421 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,821])
    ⟨p2,p2,p5,p821,True.intro⟩ (by decide +kernel)

theorem p16427 : Nat.Prime 16427 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,43,191])
    ⟨p2,p43,p191,True.intro⟩ (by decide +kernel)

theorem p16433 : Nat.Prime 16433 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,13,79])
    ⟨p2,p2,p2,p2,p13,p79,True.intro⟩ (by decide +kernel)

theorem p16447 : Nat.Prime 16447 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,2741])
    ⟨p2,p3,p2741,True.intro⟩ (by decide +kernel)

theorem p16451 : Nat.Prime 16451 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,5,7,47])
    ⟨p2,p5,p5,p7,p47,True.intro⟩ (by decide +kernel)

theorem p16481 : Nat.Prime 16481 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,2,2,5,103])
    ⟨p2,p2,p2,p2,p2,p5,p103,True.intro⟩ (by decide +kernel)

theorem p16487 : Nat.Prime 16487 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,8243])
    ⟨p2,p8243,True.intro⟩ (by decide +kernel)

theorem p16493 : Nat.Prime 16493 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,19,31])
    ⟨p2,p2,p7,p19,p31,True.intro⟩ (by decide +kernel)

theorem p16529 : Nat.Prime 16529 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1033])
    ⟨p2,p2,p2,p2,p1033,True.intro⟩ (by decide +kernel)

theorem p16547 : Nat.Prime 16547 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8273])
    ⟨p2,p8273,True.intro⟩ (by decide +kernel)

theorem p16553 : Nat.Prime 16553 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2069])
    ⟨p2,p2,p2,p2069,True.intro⟩ (by decide +kernel)

theorem p16561 : Nat.Prime 16561 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,3,5,23])
    ⟨p2,p2,p2,p2,p3,p3,p5,p23,True.intro⟩ (by decide +kernel)

theorem p16567 : Nat.Prime 16567 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,11,251])
    ⟨p2,p3,p11,p251,True.intro⟩ (by decide +kernel)

theorem p16573 : Nat.Prime 16573 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1381])
    ⟨p2,p2,p3,p1381,True.intro⟩ (by decide +kernel)

theorem p16603 : Nat.Prime 16603 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,2767])
    ⟨p2,p3,p2767,True.intro⟩ (by decide +kernel)

theorem p16631 : Nat.Prime 16631 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,5,1663])
    ⟨p2,p5,p1663,True.intro⟩ (by decide +kernel)

theorem p16633 : Nat.Prime 16633 :=
  prime_packet (g:=15) (width:=16) (qs:=[2,2,2,3,3,3,7,11])
    ⟨p2,p2,p2,p3,p3,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p16649 : Nat.Prime 16649 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2081])
    ⟨p2,p2,p2,p2081,True.intro⟩ (by decide +kernel)

theorem p16657 : Nat.Prime 16657 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,347])
    ⟨p2,p2,p2,p2,p3,p347,True.intro⟩ (by decide +kernel)

theorem p16661 : Nat.Prime 16661 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,5,7,7,17])
    ⟨p2,p2,p5,p7,p7,p17,True.intro⟩ (by decide +kernel)

theorem p16699 : Nat.Prime 16699 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,11,11,23])
    ⟨p2,p3,p11,p11,p23,True.intro⟩ (by decide +kernel)

theorem p16703 : Nat.Prime 16703 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,1193])
    ⟨p2,p7,p1193,True.intro⟩ (by decide +kernel)

theorem p16729 : Nat.Prime 16729 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,3,17,41])
    ⟨p2,p2,p2,p3,p17,p41,True.intro⟩ (by decide +kernel)

theorem p16747 : Nat.Prime 16747 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,2791])
    ⟨p2,p3,p2791,True.intro⟩ (by decide +kernel)

theorem p16759 : Nat.Prime 16759 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,7,7,19])
    ⟨p2,p3,p3,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p16823 : Nat.Prime 16823 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13,647])
    ⟨p2,p13,p647,True.intro⟩ (by decide +kernel)

theorem p16829 : Nat.Prime 16829 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,601])
    ⟨p2,p2,p7,p601,True.intro⟩ (by decide +kernel)

theorem p16831 : Nat.Prime 16831 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,5,11,17])
    ⟨p2,p3,p3,p5,p11,p17,True.intro⟩ (by decide +kernel)

theorem p16843 : Nat.Prime 16843 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,401])
    ⟨p2,p3,p7,p401,True.intro⟩ (by decide +kernel)

theorem p16871 : Nat.Prime 16871 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,5,7,241])
    ⟨p2,p5,p7,p241,True.intro⟩ (by decide +kernel)

theorem p16883 : Nat.Prime 16883 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,23,367])
    ⟨p2,p23,p367,True.intro⟩ (by decide +kernel)

theorem p16889 : Nat.Prime 16889 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2111])
    ⟨p2,p2,p2,p2111,True.intro⟩ (by decide +kernel)

theorem p16901 : Nat.Prime 16901 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,5,13,13])
    ⟨p2,p2,p5,p5,p13,p13,True.intro⟩ (by decide +kernel)

theorem p16903 : Nat.Prime 16903 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,313])
    ⟨p2,p3,p3,p3,p313,True.intro⟩ (by decide +kernel)

theorem p16921 : Nat.Prime 16921 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,2,2,3,3,5,47])
    ⟨p2,p2,p2,p3,p3,p5,p47,True.intro⟩ (by decide +kernel)

theorem p16927 : Nat.Prime 16927 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,7,13,31])
    ⟨p2,p3,p7,p13,p31,True.intro⟩ (by decide +kernel)

theorem p16931 : Nat.Prime 16931 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,1693])
    ⟨p2,p5,p1693,True.intro⟩ (by decide +kernel)

theorem p16937 : Nat.Prime 16937 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,29,73])
    ⟨p2,p2,p2,p29,p73,True.intro⟩ (by decide +kernel)

theorem p16981 : Nat.Prime 16981 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,283])
    ⟨p2,p2,p3,p5,p283,True.intro⟩ (by decide +kernel)

theorem p17011 : Nat.Prime 17011 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,3,3,5,7])
    ⟨p2,p3,p3,p3,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p17021 : Nat.Prime 17021 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,23,37])
    ⟨p2,p2,p5,p23,p37,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

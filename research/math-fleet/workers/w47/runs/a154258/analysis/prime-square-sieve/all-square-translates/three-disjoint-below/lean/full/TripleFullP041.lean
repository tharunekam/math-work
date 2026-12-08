import AllSquareTriples
import TripleFullP000
import TripleFullP031
import TripleFullP009
import TripleFullP002
import TripleFullP001
import TripleFullP014
import TripleFullP007
import TripleFullP005
import TripleFullP003
import TripleFullP017
import TripleFullP022
import TripleFullP032
import TripleFullP010
import TripleFullP004
import TripleFullP006
import TripleFullP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p96479 : Nat.Prime 96479 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,48239])
    ⟨p2,p48239,True.intro⟩ (by decide +kernel)

theorem p96493 : Nat.Prime 96493 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,11,17,43])
    ⟨p2,p2,p3,p11,p17,p43,True.intro⟩ (by decide +kernel)

theorem p96587 : Nat.Prime 96587 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,6899])
    ⟨p2,p7,p6899,True.intro⟩ (by decide +kernel)

theorem p96661 : Nat.Prime 96661 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,3,3,3,5,179])
    ⟨p2,p2,p3,p3,p3,p5,p179,True.intro⟩ (by decide +kernel)

theorem p96671 : Nat.Prime 96671 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,1381])
    ⟨p2,p5,p7,p1381,True.intro⟩ (by decide +kernel)

theorem p96697 : Nat.Prime 96697 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,3,17,79])
    ⟨p2,p2,p2,p3,p3,p17,p79,True.intro⟩ (by decide +kernel)

theorem p96779 : Nat.Prime 96779 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,53,83])
    ⟨p2,p11,p53,p83,True.intro⟩ (by decide +kernel)

theorem p96851 : Nat.Prime 96851 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,13,149])
    ⟨p2,p5,p5,p13,p149,True.intro⟩ (by decide +kernel)

theorem p96907 : Nat.Prime 96907 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,31,521])
    ⟨p2,p3,p31,p521,True.intro⟩ (by decide +kernel)

theorem p96953 : Nat.Prime 96953 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,12119])
    ⟨p2,p2,p2,p12119,True.intro⟩ (by decide +kernel)

theorem p96959 : Nat.Prime 96959 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,48479])
    ⟨p2,p48479,True.intro⟩ (by decide +kernel)

theorem p97283 : Nat.Prime 97283 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,127,383])
    ⟨p2,p127,p383,True.intro⟩ (by decide +kernel)

theorem p97301 : Nat.Prime 97301 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5,7,139])
    ⟨p2,p2,p5,p5,p7,p139,True.intro⟩ (by decide +kernel)

theorem p97327 : Nat.Prime 97327 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,5407])
    ⟨p2,p3,p3,p5407,True.intro⟩ (by decide +kernel)

theorem p97369 : Nat.Prime 97369 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,4057])
    ⟨p2,p2,p2,p3,p4057,True.intro⟩ (by decide +kernel)

theorem p97373 : Nat.Prime 97373 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,11,2213])
    ⟨p2,p2,p11,p2213,True.intro⟩ (by decide +kernel)

theorem p97381 : Nat.Prime 97381 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,5,541])
    ⟨p2,p2,p3,p3,p5,p541,True.intro⟩ (by decide +kernel)

theorem p97387 : Nat.Prime 97387 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,16231])
    ⟨p2,p3,p16231,True.intro⟩ (by decide +kernel)

theorem p97459 : Nat.Prime 97459 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,37,439])
    ⟨p2,p3,p37,p439,True.intro⟩ (by decide +kernel)

theorem p97511 : Nat.Prime 97511 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,7,199])
    ⟨p2,p5,p7,p7,p199,True.intro⟩ (by decide +kernel)

theorem p97549 : Nat.Prime 97549 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,739])
    ⟨p2,p2,p3,p11,p739,True.intro⟩ (by decide +kernel)

theorem p97579 : Nat.Prime 97579 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,13,139])
    ⟨p2,p3,p3,p3,p13,p139,True.intro⟩ (by decide +kernel)

theorem p97583 : Nat.Prime 97583 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,97,503])
    ⟨p2,p97,p503,True.intro⟩ (by decide +kernel)

theorem p97777 : Nat.Prime 97777 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,2,2,2,3,3,7,97])
    ⟨p2,p2,p2,p2,p3,p3,p7,p97,True.intro⟩ (by decide +kernel)

theorem p97789 : Nat.Prime 97789 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,29,281])
    ⟨p2,p2,p3,p29,p281,True.intro⟩ (by decide +kernel)

theorem p97843 : Nat.Prime 97843 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,23,709])
    ⟨p2,p3,p23,p709,True.intro⟩ (by decide +kernel)

theorem p97987 : Nat.Prime 97987 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,2333])
    ⟨p2,p3,p7,p2333,True.intro⟩ (by decide +kernel)

theorem p98047 : Nat.Prime 98047 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,13,419])
    ⟨p2,p3,p3,p13,p419,True.intro⟩ (by decide +kernel)

theorem p98123 : Nat.Prime 98123 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,71,691])
    ⟨p2,p71,p691,True.intro⟩ (by decide +kernel)

theorem p98269 : Nat.Prime 98269 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,19,431])
    ⟨p2,p2,p3,p19,p431,True.intro⟩ (by decide +kernel)

theorem p98369 : Nat.Prime 98369 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,29,53])
    ⟨p2,p2,p2,p2,p2,p2,p29,p53,True.intro⟩ (by decide +kernel)

theorem p98419 : Nat.Prime 98419 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,47,349])
    ⟨p2,p3,p47,p349,True.intro⟩ (by decide +kernel)

theorem p98467 : Nat.Prime 98467 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,16411])
    ⟨p2,p3,p16411,True.intro⟩ (by decide +kernel)

theorem p98519 : Nat.Prime 98519 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,7,31,227])
    ⟨p2,p7,p31,p227,True.intro⟩ (by decide +kernel)

theorem p98543 : Nat.Prime 98543 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,29,1699])
    ⟨p2,p29,p1699,True.intro⟩ (by decide +kernel)

theorem p98731 : Nat.Prime 98731 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5,1097])
    ⟨p2,p3,p3,p5,p1097,True.intro⟩ (by decide +kernel)

theorem p98837 : Nat.Prime 98837 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,24709])
    ⟨p2,p2,p24709,True.intro⟩ (by decide +kernel)

theorem p98963 : Nat.Prime 98963 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,49481])
    ⟨p2,p49481,True.intro⟩ (by decide +kernel)

theorem p98993 : Nat.Prime 98993 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,23,269])
    ⟨p2,p2,p2,p2,p23,p269,True.intro⟩ (by decide +kernel)

theorem p99103 : Nat.Prime 99103 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,83,199])
    ⟨p2,p3,p83,p199,True.intro⟩ (by decide +kernel)

theorem p99133 : Nat.Prime 99133 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,751])
    ⟨p2,p2,p3,p11,p751,True.intro⟩ (by decide +kernel)

theorem p99241 : Nat.Prime 99241 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,5,827])
    ⟨p2,p2,p2,p3,p5,p827,True.intro⟩ (by decide +kernel)

theorem p99367 : Nat.Prime 99367 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,16561])
    ⟨p2,p3,p16561,True.intro⟩ (by decide +kernel)

theorem p99371 : Nat.Prime 99371 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,19,523])
    ⟨p2,p5,p19,p523,True.intro⟩ (by decide +kernel)

theorem p99487 : Nat.Prime 99487 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,5527])
    ⟨p2,p3,p3,p5527,True.intro⟩ (by decide +kernel)

theorem p99581 : Nat.Prime 99581 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,13,383])
    ⟨p2,p2,p5,p13,p383,True.intro⟩ (by decide +kernel)

theorem p99623 : Nat.Prime 99623 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,49811])
    ⟨p2,p49811,True.intro⟩ (by decide +kernel)

theorem p99689 : Nat.Prime 99689 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,17,733])
    ⟨p2,p2,p2,p17,p733,True.intro⟩ (by decide +kernel)

theorem p99733 : Nat.Prime 99733 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,8311])
    ⟨p2,p2,p3,p8311,True.intro⟩ (by decide +kernel)

theorem p99787 : Nat.Prime 99787 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,16631])
    ⟨p2,p3,p16631,True.intro⟩ (by decide +kernel)

theorem p99793 : Nat.Prime 99793 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,3,3,3,7,11])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p99859 : Nat.Prime 99859 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11,17,89])
    ⟨p2,p3,p11,p17,p89,True.intro⟩ (by decide +kernel)

theorem p99991 : Nat.Prime 99991 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,5,11,101])
    ⟨p2,p3,p3,p5,p11,p101,True.intro⟩ (by decide +kernel)

theorem p100003 : Nat.Prime 100003 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,2381])
    ⟨p2,p3,p7,p2381,True.intro⟩ (by decide +kernel)

theorem p100103 : Nat.Prime 100103 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,50051])
    ⟨p2,p50051,True.intro⟩ (by decide +kernel)

theorem p100183 : Nat.Prime 100183 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,59,283])
    ⟨p2,p3,p59,p283,True.intro⟩ (by decide +kernel)

theorem p100271 : Nat.Prime 100271 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,5,37,271])
    ⟨p2,p5,p37,p271,True.intro⟩ (by decide +kernel)

theorem p100297 : Nat.Prime 100297 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,3,3,7,199])
    ⟨p2,p2,p2,p3,p3,p7,p199,True.intro⟩ (by decide +kernel)

theorem p100517 : Nat.Prime 100517 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,1933])
    ⟨p2,p2,p13,p1933,True.intro⟩ (by decide +kernel)

theorem p100591 : Nat.Prime 100591 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,5,7,479])
    ⟨p2,p3,p5,p7,p479,True.intro⟩ (by decide +kernel)

theorem p100799 : Nat.Prime 100799 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,101,499])
    ⟨p2,p101,p499,True.intro⟩ (by decide +kernel)

theorem p100823 : Nat.Prime 100823 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,50411])
    ⟨p2,p50411,True.intro⟩ (by decide +kernel)

theorem p100829 : Nat.Prime 100829 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,13,277])
    ⟨p2,p2,p7,p13,p277,True.intro⟩ (by decide +kernel)

theorem p100943 : Nat.Prime 100943 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,41,1231])
    ⟨p2,p41,p1231,True.intro⟩ (by decide +kernel)

theorem p101107 : Nat.Prime 101107 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,41,137])
    ⟨p2,p3,p3,p41,p137,True.intro⟩ (by decide +kernel)

theorem p101149 : Nat.Prime 101149 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,8429])
    ⟨p2,p2,p3,p8429,True.intro⟩ (by decide +kernel)

theorem p101197 : Nat.Prime 101197 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,937])
    ⟨p2,p2,p3,p3,p3,p937,True.intro⟩ (by decide +kernel)

theorem p101429 : Nat.Prime 101429 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,25357])
    ⟨p2,p2,p25357,True.intro⟩ (by decide +kernel)

theorem p101533 : Nat.Prime 101533 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,8461])
    ⟨p2,p2,p3,p8461,True.intro⟩ (by decide +kernel)

theorem p101561 : Nat.Prime 101561 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,2539])
    ⟨p2,p2,p2,p5,p2539,True.intro⟩ (by decide +kernel)

theorem p101641 : Nat.Prime 101641 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,3,5,7,11,11])
    ⟨p2,p2,p2,p3,p5,p7,p11,p11,True.intro⟩ (by decide +kernel)

theorem p101693 : Nat.Prime 101693 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,25423])
    ⟨p2,p2,p25423,True.intro⟩ (by decide +kernel)

theorem p101749 : Nat.Prime 101749 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,61,139])
    ⟨p2,p2,p3,p61,p139,True.intro⟩ (by decide +kernel)

theorem p102023 : Nat.Prime 102023 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,29,1759])
    ⟨p2,p29,p1759,True.intro⟩ (by decide +kernel)

theorem p102043 : Nat.Prime 102043 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,5669])
    ⟨p2,p3,p3,p5669,True.intro⟩ (by decide +kernel)

theorem p102071 : Nat.Prime 102071 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,59,173])
    ⟨p2,p5,p59,p173,True.intro⟩ (by decide +kernel)

theorem p102107 : Nat.Prime 102107 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,19,2687])
    ⟨p2,p19,p2687,True.intro⟩ (by decide +kernel)

theorem p102121 : Nat.Prime 102121 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,5,23,37])
    ⟨p2,p2,p2,p3,p5,p23,p37,True.intro⟩ (by decide +kernel)

theorem p102251 : Nat.Prime 102251 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,5,409])
    ⟨p2,p5,p5,p5,p409,True.intro⟩ (by decide +kernel)

theorem p102293 : Nat.Prime 102293 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,107,239])
    ⟨p2,p2,p107,p239,True.intro⟩ (by decide +kernel)

theorem p102299 : Nat.Prime 102299 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,7307])
    ⟨p2,p7,p7307,True.intro⟩ (by decide +kernel)

theorem p102451 : Nat.Prime 102451 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,5,683])
    ⟨p2,p3,p5,p5,p683,True.intro⟩ (by decide +kernel)

theorem p102523 : Nat.Prime 102523 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,2441])
    ⟨p2,p3,p7,p2441,True.intro⟩ (by decide +kernel)

theorem p102587 : Nat.Prime 102587 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,4663])
    ⟨p2,p11,p4663,True.intro⟩ (by decide +kernel)

theorem p102607 : Nat.Prime 102607 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,7,7,349])
    ⟨p2,p3,p7,p7,p349,True.intro⟩ (by decide +kernel)

theorem p102769 : Nat.Prime 102769 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,3,2141])
    ⟨p2,p2,p2,p2,p3,p2141,True.intro⟩ (by decide +kernel)

theorem p102797 : Nat.Prime 102797 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,31,829])
    ⟨p2,p2,p31,p829,True.intro⟩ (by decide +kernel)

theorem p102881 : Nat.Prime 102881 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,5,643])
    ⟨p2,p2,p2,p2,p2,p5,p643,True.intro⟩ (by decide +kernel)

theorem p102929 : Nat.Prime 102929 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,2,7,919])
    ⟨p2,p2,p2,p2,p7,p919,True.intro⟩ (by decide +kernel)

theorem p102931 : Nat.Prime 102931 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,47,73])
    ⟨p2,p3,p5,p47,p73,True.intro⟩ (by decide +kernel)

theorem p102983 : Nat.Prime 102983 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,31,151])
    ⟨p2,p11,p31,p151,True.intro⟩ (by decide +kernel)

theorem p103561 : Nat.Prime 103561 :=
  prime_packet (g:=21) (width:=18) (qs:=[2,2,2,3,5,863])
    ⟨p2,p2,p2,p3,p5,p863,True.intro⟩ (by decide +kernel)

theorem p103613 : Nat.Prime 103613 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,25903])
    ⟨p2,p2,p25903,True.intro⟩ (by decide +kernel)

theorem p103643 : Nat.Prime 103643 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,11,673])
    ⟨p2,p7,p11,p673,True.intro⟩ (by decide +kernel)

theorem p103811 : Nat.Prime 103811 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7,1483])
    ⟨p2,p5,p7,p1483,True.intro⟩ (by decide +kernel)

theorem p103913 : Nat.Prime 103913 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,31,419])
    ⟨p2,p2,p2,p31,p419,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

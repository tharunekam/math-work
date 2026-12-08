import AllSquareTriples
import TripleFullP000
import TripleFullP006
import TripleFullP001
import TripleFullP002
import TripleFullP011
import TripleFullP003
import TripleFullP012
import TripleFullP004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p18413 : Nat.Prime 18413 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4603])
    ⟨p2,p2,p4603,True.intro⟩ (by decide +kernel)

theorem p18427 : Nat.Prime 18427 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,37,83])
    ⟨p2,p3,p37,p83,True.intro⟩ (by decide +kernel)

theorem p18439 : Nat.Prime 18439 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,7,439])
    ⟨p2,p3,p7,p439,True.intro⟩ (by decide +kernel)

theorem p18451 : Nat.Prime 18451 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,5,41])
    ⟨p2,p3,p3,p5,p5,p41,True.intro⟩ (by decide +kernel)

theorem p18457 : Nat.Prime 18457 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,769])
    ⟨p2,p2,p2,p3,p769,True.intro⟩ (by decide +kernel)

theorem p18461 : Nat.Prime 18461 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,13,71])
    ⟨p2,p2,p5,p13,p71,True.intro⟩ (by decide +kernel)

theorem p18481 : Nat.Prime 18481 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,2,3,5,7,11])
    ⟨p2,p2,p2,p2,p3,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p18493 : Nat.Prime 18493 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,23,67])
    ⟨p2,p2,p3,p23,p67,True.intro⟩ (by decide +kernel)

theorem p18521 : Nat.Prime 18521 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,463])
    ⟨p2,p2,p2,p5,p463,True.intro⟩ (by decide +kernel)

theorem p18523 : Nat.Prime 18523 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,7,7,7])
    ⟨p2,p3,p3,p3,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p18583 : Nat.Prime 18583 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,19,163])
    ⟨p2,p3,p19,p163,True.intro⟩ (by decide +kernel)

theorem p18593 : Nat.Prime 18593 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,7,83])
    ⟨p2,p2,p2,p2,p2,p7,p83,True.intro⟩ (by decide +kernel)

theorem p18617 : Nat.Prime 18617 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,13,179])
    ⟨p2,p2,p2,p13,p179,True.intro⟩ (by decide +kernel)

theorem p18637 : Nat.Prime 18637 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1553])
    ⟨p2,p2,p3,p1553,True.intro⟩ (by decide +kernel)

theorem p18671 : Nat.Prime 18671 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,1867])
    ⟨p2,p5,p1867,True.intro⟩ (by decide +kernel)

theorem p18691 : Nat.Prime 18691 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,7,89])
    ⟨p2,p3,p5,p7,p89,True.intro⟩ (by decide +kernel)

theorem p18719 : Nat.Prime 18719 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,7,7,191])
    ⟨p2,p7,p7,p191,True.intro⟩ (by decide +kernel)

theorem p18731 : Nat.Prime 18731 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,1873])
    ⟨p2,p5,p1873,True.intro⟩ (by decide +kernel)

theorem p18749 : Nat.Prime 18749 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,43,109])
    ⟨p2,p2,p43,p109,True.intro⟩ (by decide +kernel)

theorem p18773 : Nat.Prime 18773 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,19,19])
    ⟨p2,p2,p13,p19,p19,True.intro⟩ (by decide +kernel)

theorem p18787 : Nat.Prime 18787 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,31,101])
    ⟨p2,p3,p31,p101,True.intro⟩ (by decide +kernel)

theorem p18797 : Nat.Prime 18797 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,37,127])
    ⟨p2,p2,p37,p127,True.intro⟩ (by decide +kernel)

theorem p18803 : Nat.Prime 18803 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,17,79])
    ⟨p2,p7,p17,p79,True.intro⟩ (by decide +kernel)

theorem p18839 : Nat.Prime 18839 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,9419])
    ⟨p2,p9419,True.intro⟩ (by decide +kernel)

theorem p18869 : Nat.Prime 18869 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,53,89])
    ⟨p2,p2,p53,p89,True.intro⟩ (by decide +kernel)

theorem p18899 : Nat.Prime 18899 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,859])
    ⟨p2,p11,p859,True.intro⟩ (by decide +kernel)

theorem p18913 : Nat.Prime 18913 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,2,3,197])
    ⟨p2,p2,p2,p2,p2,p3,p197,True.intro⟩ (by decide +kernel)

theorem p18917 : Nat.Prime 18917 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4729])
    ⟨p2,p2,p4729,True.intro⟩ (by decide +kernel)

theorem p18947 : Nat.Prime 18947 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,9473])
    ⟨p2,p9473,True.intro⟩ (by decide +kernel)

theorem p18973 : Nat.Prime 18973 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,17,31])
    ⟨p2,p2,p3,p3,p17,p31,True.intro⟩ (by decide +kernel)

theorem p19013 : Nat.Prime 19013 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,7,97])
    ⟨p2,p2,p7,p7,p97,True.intro⟩ (by decide +kernel)

theorem p19031 : Nat.Prime 19031 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,11,173])
    ⟨p2,p5,p11,p173,True.intro⟩ (by decide +kernel)

theorem p19037 : Nat.Prime 19037 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4759])
    ⟨p2,p2,p4759,True.intro⟩ (by decide +kernel)

theorem p19051 : Nat.Prime 19051 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,5,127])
    ⟨p2,p3,p5,p5,p127,True.intro⟩ (by decide +kernel)

theorem p19069 : Nat.Prime 19069 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,227])
    ⟨p2,p2,p3,p7,p227,True.intro⟩ (by decide +kernel)

theorem p19073 : Nat.Prime 19073 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,149])
    ⟨p2,p2,p2,p2,p2,p2,p2,p149,True.intro⟩ (by decide +kernel)

theorem p19121 : Nat.Prime 19121 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,2,5,239])
    ⟨p2,p2,p2,p2,p5,p239,True.intro⟩ (by decide +kernel)

theorem p19141 : Nat.Prime 19141 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,11,29])
    ⟨p2,p2,p3,p5,p11,p29,True.intro⟩ (by decide +kernel)

theorem p19163 : Nat.Prime 19163 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,13,67])
    ⟨p2,p11,p13,p67,True.intro⟩ (by decide +kernel)

theorem p19181 : Nat.Prime 19181 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,7,137])
    ⟨p2,p2,p5,p7,p137,True.intro⟩ (by decide +kernel)

theorem p19211 : Nat.Prime 19211 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,17,113])
    ⟨p2,p5,p17,p113,True.intro⟩ (by decide +kernel)

theorem p19213 : Nat.Prime 19213 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,1601])
    ⟨p2,p2,p3,p1601,True.intro⟩ (by decide +kernel)

theorem p19231 : Nat.Prime 19231 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,5,641])
    ⟨p2,p3,p5,p641,True.intro⟩ (by decide +kernel)

theorem p19237 : Nat.Prime 19237 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,229])
    ⟨p2,p2,p3,p7,p229,True.intro⟩ (by decide +kernel)

theorem p19259 : Nat.Prime 19259 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,9629])
    ⟨p2,p9629,True.intro⟩ (by decide +kernel)

theorem p19267 : Nat.Prime 19267 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,13,19])
    ⟨p2,p3,p13,p13,p19,True.intro⟩ (by decide +kernel)

theorem p19273 : Nat.Prime 19273 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,11,73])
    ⟨p2,p2,p2,p3,p11,p73,True.intro⟩ (by decide +kernel)

theorem p19301 : Nat.Prime 19301 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,5,193])
    ⟨p2,p2,p5,p5,p193,True.intro⟩ (by decide +kernel)

theorem p19309 : Nat.Prime 19309 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,1609])
    ⟨p2,p2,p3,p1609,True.intro⟩ (by decide +kernel)

theorem p19319 : Nat.Prime 19319 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,13,743])
    ⟨p2,p13,p743,True.intro⟩ (by decide +kernel)

theorem p19381 : Nat.Prime 19381 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,5,17,19])
    ⟨p2,p2,p3,p5,p17,p19,True.intro⟩ (by decide +kernel)

theorem p19387 : Nat.Prime 19387 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,359])
    ⟨p2,p3,p3,p3,p359,True.intro⟩ (by decide +kernel)

theorem p19391 : Nat.Prime 19391 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,7,277])
    ⟨p2,p5,p7,p277,True.intro⟩ (by decide +kernel)

theorem p19403 : Nat.Prime 19403 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,89,109])
    ⟨p2,p89,p109,True.intro⟩ (by decide +kernel)

theorem p19421 : Nat.Prime 19421 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,971])
    ⟨p2,p2,p5,p971,True.intro⟩ (by decide +kernel)

theorem p19423 : Nat.Prime 19423 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,13,83])
    ⟨p2,p3,p3,p13,p83,True.intro⟩ (by decide +kernel)

theorem p19429 : Nat.Prime 19429 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,1619])
    ⟨p2,p2,p3,p1619,True.intro⟩ (by decide +kernel)

theorem p19433 : Nat.Prime 19433 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,347])
    ⟨p2,p2,p2,p7,p347,True.intro⟩ (by decide +kernel)

theorem p19441 : Nat.Prime 19441 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,2,3,3,3,3,3,5])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p3,p5,True.intro⟩ (by decide +kernel)

theorem p19457 : Nat.Prime 19457 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,2,2,2,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p19,True.intro⟩ (by decide +kernel)

theorem p19471 : Nat.Prime 19471 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,5,11,59])
    ⟨p2,p3,p5,p11,p59,True.intro⟩ (by decide +kernel)

theorem p19541 : Nat.Prime 19541 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,977])
    ⟨p2,p2,p5,p977,True.intro⟩ (by decide +kernel)

theorem p19553 : Nat.Prime 19553 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,13,47])
    ⟨p2,p2,p2,p2,p2,p13,p47,True.intro⟩ (by decide +kernel)

theorem p19577 : Nat.Prime 19577 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2447])
    ⟨p2,p2,p2,p2447,True.intro⟩ (by decide +kernel)

theorem p19583 : Nat.Prime 19583 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,9791])
    ⟨p2,p9791,True.intro⟩ (by decide +kernel)

theorem p19597 : Nat.Prime 19597 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,23,71])
    ⟨p2,p2,p3,p23,p71,True.intro⟩ (by decide +kernel)

theorem p19661 : Nat.Prime 19661 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,983])
    ⟨p2,p2,p5,p983,True.intro⟩ (by decide +kernel)

theorem p19681 : Nat.Prime 19681 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,3,5,41])
    ⟨p2,p2,p2,p2,p2,p3,p5,p41,True.intro⟩ (by decide +kernel)

theorem p19697 : Nat.Prime 19697 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1231])
    ⟨p2,p2,p2,p2,p1231,True.intro⟩ (by decide +kernel)

theorem p19699 : Nat.Prime 19699 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,7,7,67])
    ⟨p2,p3,p7,p7,p67,True.intro⟩ (by decide +kernel)

theorem p19709 : Nat.Prime 19709 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,379])
    ⟨p2,p2,p13,p379,True.intro⟩ (by decide +kernel)

theorem p19717 : Nat.Prime 19717 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,31,53])
    ⟨p2,p2,p3,p31,p53,True.intro⟩ (by decide +kernel)

theorem p19727 : Nat.Prime 19727 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,1409])
    ⟨p2,p7,p1409,True.intro⟩ (by decide +kernel)

theorem p19739 : Nat.Prime 19739 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,71,139])
    ⟨p2,p71,p139,True.intro⟩ (by decide +kernel)

theorem p19751 : Nat.Prime 19751 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,5,5,79])
    ⟨p2,p5,p5,p5,p79,True.intro⟩ (by decide +kernel)

theorem p19753 : Nat.Prime 19753 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,823])
    ⟨p2,p2,p2,p3,p823,True.intro⟩ (by decide +kernel)

theorem p19759 : Nat.Prime 19759 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,37,89])
    ⟨p2,p3,p37,p89,True.intro⟩ (by decide +kernel)

theorem p19763 : Nat.Prime 19763 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,41,241])
    ⟨p2,p41,p241,True.intro⟩ (by decide +kernel)

theorem p19777 : Nat.Prime 19777 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,2,3,103])
    ⟨p2,p2,p2,p2,p2,p2,p3,p103,True.intro⟩ (by decide +kernel)

theorem p19841 : Nat.Prime 19841 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,5,31])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p31,True.intro⟩ (by decide +kernel)

theorem p19843 : Nat.Prime 19843 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,3,3307])
    ⟨p2,p3,p3307,True.intro⟩ (by decide +kernel)

theorem p19853 : Nat.Prime 19853 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,709])
    ⟨p2,p2,p7,p709,True.intro⟩ (by decide +kernel)

theorem p19861 : Nat.Prime 19861 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,3,5,331])
    ⟨p2,p2,p3,p5,p331,True.intro⟩ (by decide +kernel)

theorem p19889 : Nat.Prime 19889 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,11,113])
    ⟨p2,p2,p2,p2,p11,p113,True.intro⟩ (by decide +kernel)

theorem p19891 : Nat.Prime 19891 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,5,13,17])
    ⟨p2,p3,p3,p5,p13,p17,True.intro⟩ (by decide +kernel)

theorem p19913 : Nat.Prime 19913 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,19,131])
    ⟨p2,p2,p2,p19,p131,True.intro⟩ (by decide +kernel)

theorem p19927 : Nat.Prime 19927 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,3,3,3,41])
    ⟨p2,p3,p3,p3,p3,p3,p41,True.intro⟩ (by decide +kernel)

theorem p19949 : Nat.Prime 19949 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4987])
    ⟨p2,p2,p4987,True.intro⟩ (by decide +kernel)

theorem p19973 : Nat.Prime 19973 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4993])
    ⟨p2,p2,p4993,True.intro⟩ (by decide +kernel)

theorem p19979 : Nat.Prime 19979 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1427])
    ⟨p2,p7,p1427,True.intro⟩ (by decide +kernel)

theorem p19991 : Nat.Prime 19991 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,1999])
    ⟨p2,p5,p1999,True.intro⟩ (by decide +kernel)

theorem p19993 : Nat.Prime 19993 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,3,7,7,17])
    ⟨p2,p2,p2,p3,p7,p7,p17,True.intro⟩ (by decide +kernel)

theorem p19997 : Nat.Prime 19997 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4999])
    ⟨p2,p2,p4999,True.intro⟩ (by decide +kernel)

theorem p20011 : Nat.Prime 20011 :=
  prime_packet (g:=12) (width:=16) (qs:=[2,3,5,23,29])
    ⟨p2,p3,p5,p23,p29,True.intro⟩ (by decide +kernel)

theorem p20023 : Nat.Prime 20023 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,47,71])
    ⟨p2,p3,p47,p71,True.intro⟩ (by decide +kernel)

theorem p20029 : Nat.Prime 20029 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1669])
    ⟨p2,p2,p3,p1669,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull

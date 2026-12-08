import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P008
import Adj3200001X3220000P003
import Adj3200001X3220000P004
import Adj3200001X3220000P002
import Adj3200001X3220000P001

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p12289 : Nat.Prime 12289 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,3])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,True.intro⟩ (by decide +kernel)

theorem p12323 : Nat.Prime 12323 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,61,101])
    ⟨p2,p61,p101,True.intro⟩ (by decide +kernel)

theorem p12329 : Nat.Prime 12329 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,23,67])
    ⟨p2,p2,p2,p23,p67,True.intro⟩ (by decide +kernel)

theorem p12343 : Nat.Prime 12343 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,11,11,17])
    ⟨p2,p3,p11,p11,p17,True.intro⟩ (by decide +kernel)

theorem p12347 : Nat.Prime 12347 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6173])
    ⟨p2,p6173,True.intro⟩ (by decide +kernel)

theorem p12377 : Nat.Prime 12377 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,2,7,13,17])
    ⟨p2,p2,p2,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p12379 : Nat.Prime 12379 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,2063])
    ⟨p2,p3,p2063,True.intro⟩ (by decide +kernel)

theorem p12391 : Nat.Prime 12391 :=
  prime_packet (g:=26) (width:=15) (qs:=[2,3,5,7,59])
    ⟨p2,p3,p5,p7,p59,True.intro⟩ (by decide +kernel)

theorem p12401 : Nat.Prime 12401 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,5,5,31])
    ⟨p2,p2,p2,p2,p5,p5,p31,True.intro⟩ (by decide +kernel)

theorem p12409 : Nat.Prime 12409 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,11,47])
    ⟨p2,p2,p2,p3,p11,p47,True.intro⟩ (by decide +kernel)

theorem p12413 : Nat.Prime 12413 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,29,107])
    ⟨p2,p2,p29,p107,True.intro⟩ (by decide +kernel)

theorem p12421 : Nat.Prime 12421 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,3,3,3,5,23])
    ⟨p2,p2,p3,p3,p3,p5,p23,True.intro⟩ (by decide +kernel)

theorem p12437 : Nat.Prime 12437 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3109])
    ⟨p2,p2,p3109,True.intro⟩ (by decide +kernel)

theorem p12451 : Nat.Prime 12451 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,5,83])
    ⟨p2,p3,p5,p5,p83,True.intro⟩ (by decide +kernel)

theorem p12473 : Nat.Prime 12473 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1559])
    ⟨p2,p2,p2,p1559,True.intro⟩ (by decide +kernel)

theorem p12479 : Nat.Prime 12479 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,17,367])
    ⟨p2,p17,p367,True.intro⟩ (by decide +kernel)

theorem p12487 : Nat.Prime 12487 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2081])
    ⟨p2,p3,p2081,True.intro⟩ (by decide +kernel)

theorem p12491 : Nat.Prime 12491 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1249])
    ⟨p2,p5,p1249,True.intro⟩ (by decide +kernel)

theorem p12497 : Nat.Prime 12497 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,11,71])
    ⟨p2,p2,p2,p2,p11,p71,True.intro⟩ (by decide +kernel)

theorem p12503 : Nat.Prime 12503 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7,19,47])
    ⟨p2,p7,p19,p47,True.intro⟩ (by decide +kernel)

theorem p12511 : Nat.Prime 12511 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,5,139])
    ⟨p2,p3,p3,p5,p139,True.intro⟩ (by decide +kernel)

theorem p12517 : Nat.Prime 12517 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,7,149])
    ⟨p2,p2,p3,p7,p149,True.intro⟩ (by decide +kernel)

theorem p12527 : Nat.Prime 12527 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6263])
    ⟨p2,p6263,True.intro⟩ (by decide +kernel)

theorem p12539 : Nat.Prime 12539 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6269])
    ⟨p2,p6269,True.intro⟩ (by decide +kernel)

theorem p12547 : Nat.Prime 12547 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,17,41])
    ⟨p2,p3,p3,p17,p41,True.intro⟩ (by decide +kernel)

theorem p12553 : Nat.Prime 12553 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,523])
    ⟨p2,p2,p2,p3,p523,True.intro⟩ (by decide +kernel)

theorem p12569 : Nat.Prime 12569 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1571])
    ⟨p2,p2,p2,p1571,True.intro⟩ (by decide +kernel)

theorem p12577 : Nat.Prime 12577 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,2,2,3,131])
    ⟨p2,p2,p2,p2,p2,p3,p131,True.intro⟩ (by decide +kernel)

theorem p12583 : Nat.Prime 12583 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,3,3,233])
    ⟨p2,p3,p3,p3,p233,True.intro⟩ (by decide +kernel)

theorem p12601 : Nat.Prime 12601 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,3,3,5,5,7])
    ⟨p2,p2,p2,p3,p3,p5,p5,p7,True.intro⟩ (by decide +kernel)

theorem p12611 : Nat.Prime 12611 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,13,97])
    ⟨p2,p5,p13,p97,True.intro⟩ (by decide +kernel)

theorem p12613 : Nat.Prime 12613 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1051])
    ⟨p2,p2,p3,p1051,True.intro⟩ (by decide +kernel)

theorem p12637 : Nat.Prime 12637 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,3,3,13])
    ⟨p2,p2,p3,p3,p3,p3,p3,p13,True.intro⟩ (by decide +kernel)

theorem p12641 : Nat.Prime 12641 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,5,79])
    ⟨p2,p2,p2,p2,p2,p5,p79,True.intro⟩ (by decide +kernel)

theorem p12647 : Nat.Prime 12647 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6323])
    ⟨p2,p6323,True.intro⟩ (by decide +kernel)

theorem p12653 : Nat.Prime 12653 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3163])
    ⟨p2,p2,p3163,True.intro⟩ (by decide +kernel)

theorem p12659 : Nat.Prime 12659 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6329])
    ⟨p2,p6329,True.intro⟩ (by decide +kernel)

theorem p12671 : Nat.Prime 12671 :=
  prime_packet (g:=14) (width:=15) (qs:=[2,5,7,181])
    ⟨p2,p5,p7,p181,True.intro⟩ (by decide +kernel)

theorem p12689 : Nat.Prime 12689 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,13,61])
    ⟨p2,p2,p2,p2,p13,p61,True.intro⟩ (by decide +kernel)

theorem p12697 : Nat.Prime 12697 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,23,23])
    ⟨p2,p2,p2,p3,p23,p23,True.intro⟩ (by decide +kernel)

theorem p12703 : Nat.Prime 12703 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,29,73])
    ⟨p2,p3,p29,p73,True.intro⟩ (by decide +kernel)

theorem p12713 : Nat.Prime 12713 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,227])
    ⟨p2,p2,p2,p7,p227,True.intro⟩ (by decide +kernel)

theorem p12721 : Nat.Prime 12721 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,2,3,5,53])
    ⟨p2,p2,p2,p2,p3,p5,p53,True.intro⟩ (by decide +kernel)

theorem p12739 : Nat.Prime 12739 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,11,193])
    ⟨p2,p3,p11,p193,True.intro⟩ (by decide +kernel)

theorem p12743 : Nat.Prime 12743 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,23,277])
    ⟨p2,p23,p277,True.intro⟩ (by decide +kernel)

theorem p12757 : Nat.Prime 12757 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1063])
    ⟨p2,p2,p3,p1063,True.intro⟩ (by decide +kernel)

theorem p12763 : Nat.Prime 12763 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,709])
    ⟨p2,p3,p3,p709,True.intro⟩ (by decide +kernel)

theorem p12781 : Nat.Prime 12781 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,5,71])
    ⟨p2,p2,p3,p3,p5,p71,True.intro⟩ (by decide +kernel)

theorem p12791 : Nat.Prime 12791 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,1279])
    ⟨p2,p5,p1279,True.intro⟩ (by decide +kernel)

theorem p12799 : Nat.Prime 12799 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,3,3,3,3,79])
    ⟨p2,p3,p3,p3,p3,p79,True.intro⟩ (by decide +kernel)

theorem p12809 : Nat.Prime 12809 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1601])
    ⟨p2,p2,p2,p1601,True.intro⟩ (by decide +kernel)

theorem p12821 : Nat.Prime 12821 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,641])
    ⟨p2,p2,p5,p641,True.intro⟩ (by decide +kernel)

theorem p12823 : Nat.Prime 12823 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2137])
    ⟨p2,p3,p2137,True.intro⟩ (by decide +kernel)

theorem p12829 : Nat.Prime 12829 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1069])
    ⟨p2,p2,p3,p1069,True.intro⟩ (by decide +kernel)

theorem p12841 : Nat.Prime 12841 :=
  prime_packet (g:=21) (width:=15) (qs:=[2,2,2,3,5,107])
    ⟨p2,p2,p2,p3,p5,p107,True.intro⟩ (by decide +kernel)

theorem p12853 : Nat.Prime 12853 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,3,3,7,17])
    ⟨p2,p2,p3,p3,p3,p7,p17,True.intro⟩ (by decide +kernel)

theorem p12889 : Nat.Prime 12889 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,3,3,179])
    ⟨p2,p2,p2,p3,p3,p179,True.intro⟩ (by decide +kernel)

theorem p12893 : Nat.Prime 12893 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,11,293])
    ⟨p2,p2,p11,p293,True.intro⟩ (by decide +kernel)

theorem p12911 : Nat.Prime 12911 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,5,1291])
    ⟨p2,p5,p1291,True.intro⟩ (by decide +kernel)

theorem p12917 : Nat.Prime 12917 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3229])
    ⟨p2,p2,p3229,True.intro⟩ (by decide +kernel)

theorem p12923 : Nat.Prime 12923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,13,71])
    ⟨p2,p7,p13,p71,True.intro⟩ (by decide +kernel)

theorem p12941 : Nat.Prime 12941 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,647])
    ⟨p2,p2,p5,p647,True.intro⟩ (by decide +kernel)

theorem p12953 : Nat.Prime 12953 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1619])
    ⟨p2,p2,p2,p1619,True.intro⟩ (by decide +kernel)

theorem p12959 : Nat.Prime 12959 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,11,19,31])
    ⟨p2,p11,p19,p31,True.intro⟩ (by decide +kernel)

theorem p12967 : Nat.Prime 12967 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2161])
    ⟨p2,p3,p2161,True.intro⟩ (by decide +kernel)

theorem p12973 : Nat.Prime 12973 :=
  prime_packet (g:=14) (width:=15) (qs:=[2,2,3,23,47])
    ⟨p2,p2,p3,p23,p47,True.intro⟩ (by decide +kernel)

theorem p12979 : Nat.Prime 12979 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,7,103])
    ⟨p2,p3,p3,p7,p103,True.intro⟩ (by decide +kernel)

theorem p12983 : Nat.Prime 12983 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6491])
    ⟨p2,p6491,True.intro⟩ (by decide +kernel)

theorem p13001 : Nat.Prime 13001 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,5,5,13])
    ⟨p2,p2,p2,p5,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p13003 : Nat.Prime 13003 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,11,197])
    ⟨p2,p3,p11,p197,True.intro⟩ (by decide +kernel)

theorem p13007 : Nat.Prime 13007 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7,929])
    ⟨p2,p7,p929,True.intro⟩ (by decide +kernel)

theorem p13009 : Nat.Prime 13009 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,271])
    ⟨p2,p2,p2,p2,p3,p271,True.intro⟩ (by decide +kernel)

theorem p13033 : Nat.Prime 13033 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,181])
    ⟨p2,p2,p2,p3,p3,p181,True.intro⟩ (by decide +kernel)

theorem p13037 : Nat.Prime 13037 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3259])
    ⟨p2,p2,p3259,True.intro⟩ (by decide +kernel)

theorem p13043 : Nat.Prime 13043 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6521])
    ⟨p2,p6521,True.intro⟩ (by decide +kernel)

theorem p13049 : Nat.Prime 13049 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,233])
    ⟨p2,p2,p2,p7,p233,True.intro⟩ (by decide +kernel)

theorem p13063 : Nat.Prime 13063 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,7,311])
    ⟨p2,p3,p7,p311,True.intro⟩ (by decide +kernel)

theorem p13099 : Nat.Prime 13099 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,37,59])
    ⟨p2,p3,p37,p59,True.intro⟩ (by decide +kernel)

theorem p13103 : Nat.Prime 13103 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6551])
    ⟨p2,p6551,True.intro⟩ (by decide +kernel)

theorem p13109 : Nat.Prime 13109 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,29,113])
    ⟨p2,p2,p29,p113,True.intro⟩ (by decide +kernel)

theorem p13121 : Nat.Prime 13121 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,2,2,5,41])
    ⟨p2,p2,p2,p2,p2,p2,p5,p41,True.intro⟩ (by decide +kernel)

theorem p13127 : Nat.Prime 13127 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6563])
    ⟨p2,p6563,True.intro⟩ (by decide +kernel)

theorem p13151 : Nat.Prime 13151 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,5,5,263])
    ⟨p2,p5,p5,p263,True.intro⟩ (by decide +kernel)

theorem p13163 : Nat.Prime 13163 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6581])
    ⟨p2,p6581,True.intro⟩ (by decide +kernel)

theorem p13177 : Nat.Prime 13177 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,3,61])
    ⟨p2,p2,p2,p3,p3,p3,p61,True.intro⟩ (by decide +kernel)

theorem p13183 : Nat.Prime 13183 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,13,13,13])
    ⟨p2,p3,p13,p13,p13,True.intro⟩ (by decide +kernel)

theorem p13217 : Nat.Prime 13217 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,7,59])
    ⟨p2,p2,p2,p2,p2,p7,p59,True.intro⟩ (by decide +kernel)

theorem p13219 : Nat.Prime 13219 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2203])
    ⟨p2,p3,p2203,True.intro⟩ (by decide +kernel)

theorem p13229 : Nat.Prime 13229 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3307])
    ⟨p2,p2,p3307,True.intro⟩ (by decide +kernel)

theorem p13241 : Nat.Prime 13241 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,331])
    ⟨p2,p2,p2,p5,p331,True.intro⟩ (by decide +kernel)

theorem p13249 : Nat.Prime 13249 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,2,2,3,3,23])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p23,True.intro⟩ (by decide +kernel)

theorem p13259 : Nat.Prime 13259 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,7,947])
    ⟨p2,p7,p947,True.intro⟩ (by decide +kernel)

theorem p13267 : Nat.Prime 13267 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,11,67])
    ⟨p2,p3,p3,p11,p67,True.intro⟩ (by decide +kernel)

theorem p13291 : Nat.Prime 13291 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,443])
    ⟨p2,p3,p5,p443,True.intro⟩ (by decide +kernel)

theorem p13297 : Nat.Prime 13297 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,3,277])
    ⟨p2,p2,p2,p2,p3,p277,True.intro⟩ (by decide +kernel)

theorem p13313 : Nat.Prime 13313 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,2,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p13,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3220000

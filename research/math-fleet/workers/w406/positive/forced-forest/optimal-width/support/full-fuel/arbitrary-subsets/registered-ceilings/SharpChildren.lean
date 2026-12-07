import MathFleet.W406.CutoffSuffix
import MathFleet.W406.LucasArithmetic.PrimalityAPI

/-! Complete arithmetic continuations for the registered prime-191, 257 and 281
arms of TheBarLab's finite-43 recurrence, with W43/W36 and W114's original
states. Each consumes the 41 remaining levels while keeping D strictly
below twiceK. The first prime in a Lean word is the newest one. -/

namespace MathFleet.W406.FullFuel.SharpChildren
open Finset MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio
open MathFleet.W406.PrimeCertificates

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

private theorem p2 : Nat.Prime 2 := Nat.prime_two
private theorem p3 : Nat.Prime 3 :=
  certify_of_checks 3 2 [2] ⟨p2, True.intro⟩ (by decide +kernel)
private theorem p5 : Nat.Prime 5 :=
  certify_of_checks 5 2 [2,2] ⟨p2, ⟨p2, True.intro⟩⟩ (by decide +kernel)
private theorem p7 : Nat.Prime 7 :=
  certify_of_checks 7 3 [2,3] ⟨p2, ⟨p3, True.intro⟩⟩ (by decide +kernel)
private theorem p11 : Nat.Prime 11 :=
  certify_of_checks 11 2 [2,5] ⟨p2, ⟨p5, True.intro⟩⟩ (by decide +kernel)
private theorem p13 : Nat.Prime 13 :=
  certify_of_checks 13 2 [2,2,3] ⟨p2, ⟨p2, ⟨p3, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p17 : Nat.Prime 17 :=
  certify_of_checks 17 3 [2,2,2,2] ⟨p2, ⟨p2, ⟨p2, ⟨p2, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p19 : Nat.Prime 19 :=
  certify_of_checks 19 2 [2,3,3] ⟨p2, ⟨p3, ⟨p3, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p23 : Nat.Prime 23 :=
  certify_of_checks 23 5 [2,11] ⟨p2, ⟨p11, True.intro⟩⟩ (by decide +kernel)
private theorem p29 : Nat.Prime 29 :=
  certify_of_checks 29 2 [2,2,7] ⟨p2, ⟨p2, ⟨p7, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p31 : Nat.Prime 31 :=
  certify_of_checks 31 3 [2,3,5] ⟨p2, ⟨p3, ⟨p5, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p37 : Nat.Prime 37 :=
  certify_of_checks 37 2 [2,2,3,3] ⟨p2, ⟨p2, ⟨p3, ⟨p3, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p41 : Nat.Prime 41 :=
  certify_of_checks 41 6 [2,2,2,5] ⟨p2, ⟨p2, ⟨p2, ⟨p5, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p43 : Nat.Prime 43 :=
  certify_of_checks 43 3 [2,3,7] ⟨p2, ⟨p3, ⟨p7, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p47 : Nat.Prime 47 :=
  certify_of_checks 47 5 [2,23] ⟨p2, ⟨p23, True.intro⟩⟩ (by decide +kernel)
private theorem p53 : Nat.Prime 53 :=
  certify_of_checks 53 2 [2,2,13] ⟨p2, ⟨p2, ⟨p13, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p59 : Nat.Prime 59 :=
  certify_of_checks 59 2 [2,29] ⟨p2, ⟨p29, True.intro⟩⟩ (by decide +kernel)
private theorem p61 : Nat.Prime 61 :=
  certify_of_checks 61 2 [2,2,3,5] ⟨p2, ⟨p2, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p67 : Nat.Prime 67 :=
  certify_of_checks 67 2 [2,3,11] ⟨p2, ⟨p3, ⟨p11, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p71 : Nat.Prime 71 :=
  certify_of_checks 71 7 [2,5,7] ⟨p2, ⟨p5, ⟨p7, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p73 : Nat.Prime 73 :=
  certify_of_checks 73 5 [2,2,2,3,3] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p79 : Nat.Prime 79 :=
  certify_of_checks 79 3 [2,3,13] ⟨p2, ⟨p3, ⟨p13, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p83 : Nat.Prime 83 :=
  certify_of_checks 83 2 [2,41] ⟨p2, ⟨p41, True.intro⟩⟩ (by decide +kernel)
private theorem p89 : Nat.Prime 89 :=
  certify_of_checks 89 3 [2,2,2,11] ⟨p2, ⟨p2, ⟨p2, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p97 : Nat.Prime 97 :=
  certify_of_checks 97 5 [2,2,2,2,2,3] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certify_of_checks 101 2 [2,2,5,5] ⟨p2, ⟨p2, ⟨p5, ⟨p5, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certify_of_checks 103 5 [2,3,17] ⟨p2, ⟨p3, ⟨p17, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certify_of_checks 109 6 [2,2,3,3,3] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certify_of_checks 113 3 [2,2,2,2,7] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p7, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certify_of_checks 127 3 [2,3,3,7] ⟨p2, ⟨p3, ⟨p3, ⟨p7, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certify_of_checks 131 2 [2,5,13] ⟨p2, ⟨p5, ⟨p13, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certify_of_checks 137 3 [2,2,2,17] ⟨p2, ⟨p2, ⟨p2, ⟨p17, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certify_of_checks 139 2 [2,3,23] ⟨p2, ⟨p3, ⟨p23, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certify_of_checks 151 6 [2,3,5,5] ⟨p2, ⟨p3, ⟨p5, ⟨p5, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certify_of_checks 157 5 [2,2,3,13] ⟨p2, ⟨p2, ⟨p3, ⟨p13, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certify_of_checks 163 2 [2,3,3,3,3] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p3, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certify_of_checks 173 2 [2,2,43] ⟨p2, ⟨p2, ⟨p43, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certify_of_checks 179 2 [2,89] ⟨p2, ⟨p89, True.intro⟩⟩ (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certify_of_checks 181 2 [2,2,3,3,5] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certify_of_checks 191 19 [2,5,19] ⟨p2, ⟨p5, ⟨p19, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certify_of_checks 233 3 [2,2,2,29] ⟨p2, ⟨p2, ⟨p2, ⟨p29, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certify_of_checks 239 7 [2,7,17] ⟨p2, ⟨p7, ⟨p17, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certify_of_checks 241 7 [2,2,2,2,3,5] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certify_of_checks 257 3 [2,2,2,2,2,2,2,2] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certify_of_checks 281 3 [2,2,2,5,7] ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p7, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certify_of_checks 293 2 [2,2,73] ⟨p2, ⟨p2, ⟨p73, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certify_of_checks 307 5 [2,3,3,17] ⟨p2, ⟨p3, ⟨p3, ⟨p17, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certify_of_checks 311 17 [2,5,31] ⟨p2, ⟨p5, ⟨p31, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certify_of_checks 317 2 [2,2,79] ⟨p2, ⟨p2, ⟨p79, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certify_of_checks 331 3 [2,3,5,11] ⟨p2, ⟨p3, ⟨p5, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certify_of_checks 347 2 [2,173] ⟨p2, ⟨p173, True.intro⟩⟩ (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certify_of_checks 367 6 [2,3,61] ⟨p2, ⟨p3, ⟨p61, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certify_of_checks 373 2 [2,2,3,31] ⟨p2, ⟨p2, ⟨p3, ⟨p31, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certify_of_checks 379 2 [2,3,3,3,7] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certify_of_checks 431 7 [2,5,43] ⟨p2, ⟨p5, ⟨p43, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certify_of_checks 439 15 [2,3,73] ⟨p2, ⟨p3, ⟨p73, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certify_of_checks 463 3 [2,3,7,11] ⟨p2, ⟨p3, ⟨p7, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certify_of_checks 541 2 [2,2,3,3,3,5] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certify_of_checks 557 2 [2,2,139] ⟨p2, ⟨p2, ⟨p139, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certify_of_checks 563 2 [2,281] ⟨p2, ⟨p281, True.intro⟩⟩ (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certify_of_checks 569 3 [2,2,2,71] ⟨p2, ⟨p2, ⟨p2, ⟨p71, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certify_of_checks 653 2 [2,2,163] ⟨p2, ⟨p2, ⟨p163, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certify_of_checks 727 5 [2,3,11,11] ⟨p2, ⟨p3, ⟨p11, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certify_of_checks 751 3 [2,3,5,5,5] ⟨p2, ⟨p3, ⟨p5, ⟨p5, ⟨p5, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certify_of_checks 757 2 [2,2,3,3,3,7] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certify_of_checks 761 6 [2,2,2,5,19] ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p19, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certify_of_checks 827 2 [2,7,59] ⟨p2, ⟨p7, ⟨p59, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certify_of_checks 859 2 [2,3,11,13] ⟨p2, ⟨p3, ⟨p11, ⟨p13, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certify_of_checks 863 5 [2,431] ⟨p2, ⟨p431, True.intro⟩⟩ (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certify_of_checks 907 2 [2,3,151] ⟨p2, ⟨p3, ⟨p151, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certify_of_checks 929 3 [2,2,2,2,2,29] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p29, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certify_of_checks 997 7 [2,2,3,83] ⟨p2, ⟨p2, ⟨p3, ⟨p83, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certify_of_checks 1123 2 [2,3,11,17] ⟨p2, ⟨p3, ⟨p11, ⟨p17, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certify_of_checks 1151 17 [2,5,5,23] ⟨p2, ⟨p5, ⟨p5, ⟨p23, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certify_of_checks 1409 3 [2,2,2,2,2,2,2,11] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p11, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certify_of_checks 1447 3 [2,3,241] ⟨p2, ⟨p3, ⟨p241, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certify_of_checks 1481 3 [2,2,2,5,37] ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p37, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certify_of_checks 1607 5 [2,11,73] ⟨p2, ⟨p11, ⟨p73, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certify_of_checks 1753 7 [2,2,2,3,73] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p73, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certify_of_checks 1787 2 [2,19,47] ⟨p2, ⟨p19, ⟨p47, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certify_of_checks 1973 2 [2,2,17,29] ⟨p2, ⟨p2, ⟨p17, ⟨p29, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certify_of_checks 2357 2 [2,2,19,31] ⟨p2, ⟨p2, ⟨p19, ⟨p31, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certify_of_checks 2417 3 [2,2,2,2,151] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p151, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certify_of_checks 2423 5 [2,7,173] ⟨p2, ⟨p7, ⟨p173, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certify_of_checks 2467 2 [2,3,3,137] ⟨p2, ⟨p3, ⟨p3, ⟨p137, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certify_of_checks 2797 2 [2,2,3,233] ⟨p2, ⟨p2, ⟨p3, ⟨p233, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certify_of_checks 2971 10 [2,3,3,3,5,11] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p5, ⟨p11, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certify_of_checks 3037 2 [2,2,3,11,23] ⟨p2, ⟨p2, ⟨p3, ⟨p11, ⟨p23, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certify_of_checks 3181 7 [2,2,3,5,53] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p53, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certify_of_checks 3407 5 [2,13,131] ⟨p2, ⟨p13, ⟨p131, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certify_of_checks 3671 13 [2,5,367] ⟨p2, ⟨p5, ⟨p367, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certify_of_checks 3989 2 [2,2,997] ⟨p2, ⟨p2, ⟨p997, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certify_of_checks 4111 12 [2,3,5,137] ⟨p2, ⟨p3, ⟨p5, ⟨p137, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certify_of_checks 4831 3 [2,3,5,7,23] ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p23, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certify_of_checks 4957 2 [2,2,3,7,59] ⟨p2, ⟨p2, ⟨p3, ⟨p7, ⟨p59, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certify_of_checks 5153 5 [2,2,2,2,2,7,23] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p7, ⟨p23, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certify_of_checks 5503 3 [2,3,7,131] ⟨p2, ⟨p3, ⟨p7, ⟨p131, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certify_of_checks 5849 3 [2,2,2,17,43] ⟨p2, ⟨p2, ⟨p2, ⟨p17, ⟨p43, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certify_of_checks 6007 3 [2,3,7,11,13] ⟨p2, ⟨p3, ⟨p7, ⟨p11, ⟨p13, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certify_of_checks 6803 2 [2,19,179] ⟨p2, ⟨p19, ⟨p179, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p6959 : Nat.Prime 6959 :=
  certify_of_checks 6959 7 [2,7,7,71] ⟨p2, ⟨p7, ⟨p7, ⟨p71, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certify_of_checks 7001 3 [2,2,2,5,5,5,7] ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p5, ⟨p5, ⟨p7, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certify_of_checks 8191 17 [2,3,3,5,7,13] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8221 : Nat.Prime 8221 :=
  certify_of_checks 8221 2 [2,2,3,5,137] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p137, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certify_of_checks 8737 5 [2,2,2,2,2,3,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certify_of_checks 8951 13 [2,5,5,179] ⟨p2, ⟨p5, ⟨p5, ⟨p179, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certify_of_checks 10253 2 [2,2,11,233] ⟨p2, ⟨p2, ⟨p11, ⟨p233, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certify_of_checks 11149 10 [2,2,3,929] ⟨p2, ⟨p2, ⟨p3, ⟨p929, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certify_of_checks 11699 2 [2,5849] ⟨p2, ⟨p5849, True.intro⟩⟩ (by decide +kernel)
private theorem p11719 : Nat.Prime 11719 :=
  certify_of_checks 11719 6 [2,3,3,3,7,31] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p31, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 :=
  certify_of_checks 13313 3 [2,2,2,2,2,2,2,2,2,2,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certify_of_checks 14503 3 [2,3,2417] ⟨p2, ⟨p3, ⟨p2417, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 :=
  certify_of_checks 14639 11 [2,13,563] ⟨p2, ⟨p13, ⟨p563, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p14879 : Nat.Prime 14879 :=
  certify_of_checks 14879 7 [2,43,173] ⟨p2, ⟨p43, ⟨p173, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p15269 : Nat.Prime 15269 :=
  certify_of_checks 15269 2 [2,2,11,347] ⟨p2, ⟨p2, ⟨p11, ⟨p347, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p17443 : Nat.Prime 17443 :=
  certify_of_checks 17443 2 [2,3,3,3,17,19] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p17, ⟨p19, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p19457 : Nat.Prime 19457 :=
  certify_of_checks 19457 3 [2,2,2,2,2,2,2,2,2,2,19] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p19571 : Nat.Prime 19571 :=
  certify_of_checks 19571 2 [2,5,19,103] ⟨p2, ⟨p5, ⟨p19, ⟨p103, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p20507 : Nat.Prime 20507 :=
  certify_of_checks 20507 2 [2,10253] ⟨p2, ⟨p10253, True.intro⟩⟩ (by decide +kernel)
private theorem p21491 : Nat.Prime 21491 :=
  certify_of_checks 21491 2 [2,5,7,307] ⟨p2, ⟨p5, ⟨p7, ⟨p307, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p21683 : Nat.Prime 21683 :=
  certify_of_checks 21683 2 [2,37,293] ⟨p2, ⟨p37, ⟨p293, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  certify_of_checks 23399 17 [2,11699] ⟨p2, ⟨p11699, True.intro⟩⟩ (by decide +kernel)
private theorem p23957 : Nat.Prime 23957 :=
  certify_of_checks 23957 2 [2,2,53,113] ⟨p2, ⟨p2, ⟨p53, ⟨p113, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p29077 : Nat.Prime 29077 :=
  certify_of_checks 29077 2 [2,2,3,2423] ⟨p2, ⟨p2, ⟨p3, ⟨p2423, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p29759 : Nat.Prime 29759 :=
  certify_of_checks 29759 7 [2,14879] ⟨p2, ⟨p14879, True.intro⟩⟩ (by decide +kernel)
private theorem p31649 : Nat.Prime 31649 :=
  certify_of_checks 31649 3 [2,2,2,2,2,23,43] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p23, ⟨p43, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p32297 : Nat.Prime 32297 :=
  certify_of_checks 32297 3 [2,2,2,11,367] ⟨p2, ⟨p2, ⟨p2, ⟨p11, ⟨p367, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p37321 : Nat.Prime 37321 :=
  certify_of_checks 37321 23 [2,2,2,3,5,311] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p311, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p40819 : Nat.Prime 40819 :=
  certify_of_checks 40819 3 [2,3,6803] ⟨p2, ⟨p3, ⟨p6803, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p47903 : Nat.Prime 47903 :=
  certify_of_checks 47903 7 [2,43,557] ⟨p2, ⟨p43, ⟨p557, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p48593 : Nat.Prime 48593 :=
  certify_of_checks 48593 3 [2,2,2,2,3037] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3037, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p58013 : Nat.Prime 58013 :=
  certify_of_checks 58013 2 [2,2,14503] ⟨p2, ⟨p2, ⟨p14503, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p67453 : Nat.Prime 67453 :=
  certify_of_checks 67453 2 [2,2,3,7,11,73] ⟨p2, ⟨p2, ⟨p3, ⟨p7, ⟨p11, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p75347 : Nat.Prime 75347 :=
  certify_of_checks 75347 2 [2,101,373] ⟨p2, ⟨p101, ⟨p373, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p78311 : Nat.Prime 78311 :=
  certify_of_checks 78311 14 [2,5,41,191] ⟨p2, ⟨p5, ⟨p41, ⟨p191, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p85447 : Nat.Prime 85447 :=
  certify_of_checks 85447 3 [2,3,3,47,101] ⟨p2, ⟨p3, ⟨p3, ⟨p47, ⟨p101, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p128341 : Nat.Prime 128341 :=
  certify_of_checks 128341 2 [2,2,3,3,5,23,31] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p23, ⟨p31, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p131071 : Nat.Prime 131071 :=
  certify_of_checks 131071 3 [2,3,5,17,257] ⟨p2, ⟨p3, ⟨p5, ⟨p17, ⟨p257, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p139387 : Nat.Prime 139387 :=
  certify_of_checks 139387 2 [2,3,13,1787] ⟨p2, ⟨p3, ⟨p13, ⟨p1787, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p143743 : Nat.Prime 143743 :=
  certify_of_checks 143743 3 [2,3,23957] ⟨p2, ⟨p3, ⟨p23957, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p149087 : Nat.Prime 149087 :=
  certify_of_checks 149087 5 [2,7,23,463] ⟨p2, ⟨p7, ⟨p23, ⟨p463, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p154591 : Nat.Prime 154591 :=
  certify_of_checks 154591 6 [2,3,5,5153] ⟨p2, ⟨p3, ⟨p5, ⟨p5153, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p155657 : Nat.Prime 155657 :=
  certify_of_checks 155657 3 [2,2,2,19457] ⟨p2, ⟨p2, ⟨p2, ⟨p19457, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p191657 : Nat.Prime 191657 :=
  certify_of_checks 191657 3 [2,2,2,23957] ⟨p2, ⟨p2, ⟨p2, ⟨p23957, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p243077 : Nat.Prime 243077 :=
  certify_of_checks 243077 2 [2,2,67,907] ⟨p2, ⟨p2, ⟨p67, ⟨p907, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p262111 : Nat.Prime 262111 :=
  certify_of_checks 262111 13 [2,3,5,8737] ⟨p2, ⟨p3, ⟨p5, ⟨p8737, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p263071 : Nat.Prime 263071 :=
  certify_of_checks 263071 3 [2,3,3,5,37,79] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p37, ⟨p79, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p297161 : Nat.Prime 297161 :=
  certify_of_checks 297161 3 [2,2,2,5,17,19,23] ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p17, ⟨p19, ⟨p23, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p303361 : Nat.Prime 303361 :=
  certify_of_checks 303361 23 [2,2,2,2,2,2,2,2,3,5,79] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p79, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p388111 : Nat.Prime 388111 :=
  certify_of_checks 388111 3 [2,3,5,17,761] ⟨p2, ⟨p3, ⟨p5, ⟨p17, ⟨p761, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p524221 : Nat.Prime 524221 :=
  certify_of_checks 524221 2 [2,2,3,5,8737] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p8737, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p524287 : Nat.Prime 524287 :=
  certify_of_checks 524287 3 [2,3,3,3,7,19,73] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p19, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p602047 : Nat.Prime 602047 :=
  certify_of_checks 602047 5 [2,3,3,3,11149] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p11149, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p756227 : Nat.Prime 756227 :=
  certify_of_checks 756227 2 [2,103,3671] ⟨p2, ⟨p103, ⟨p3671, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p770047 : Nat.Prime 770047 :=
  certify_of_checks 770047 29 [2,3,128341] ⟨p2, ⟨p3, ⟨p128341, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1048447 : Nat.Prime 1048447 :=
  certify_of_checks 1048447 5 [2,3,3,7,53,157] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p53, ⟨p157, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1048573 : Nat.Prime 1048573 :=
  certify_of_checks 1048573 2 [2,2,3,3,3,7,19,73] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p19, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1149943 : Nat.Prime 1149943 :=
  certify_of_checks 1149943 3 [2,3,191657] ⟨p2, ⟨p3, ⟨p191657, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1236727 : Nat.Prime 1236727 :=
  certify_of_checks 1236727 3 [2,3,3,127,541] ⟨p2, ⟨p3, ⟨p3, ⟨p127, ⟨p541, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1356247 : Nat.Prime 1356247 :=
  certify_of_checks 1356247 3 [2,3,3,75347] ⟨p2, ⟨p3, ⟨p3, ⟨p75347, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1367153 : Nat.Prime 1367153 :=
  certify_of_checks 1367153 3 [2,2,2,2,85447] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p85447, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1519153 : Nat.Prime 1519153 :=
  certify_of_checks 1519153 5 [2,2,2,2,3,31649] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p31649, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2104567 : Nat.Prime 2104567 :=
  certify_of_checks 2104567 3 [2,3,17,47,439] ⟨p2, ⟨p3, ⟨p17, ⟨p47, ⟨p439, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2473453 : Nat.Prime 2473453 :=
  certify_of_checks 2473453 2 [2,2,3,3,127,541] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p127, ⟨p541, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2734307 : Nat.Prime 2734307 :=
  certify_of_checks 2734307 2 [2,1367153] ⟨p2, ⟨p1367153, True.intro⟩⟩ (by decide +kernel)
private theorem p3380999 : Nat.Prime 3380999 :=
  certify_of_checks 3380999 13 [2,569,2971] ⟨p2, ⟨p569, ⟨p2971, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p4194271 : Nat.Prime 4194271 :=
  certify_of_checks 4194271 6 [2,3,3,5,29,1607] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p29, ⟨p1607, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5636789 : Nat.Prime 5636789 :=
  certify_of_checks 5636789 2 [2,2,29,48593] ⟨p2, ⟨p2, ⟨p29, ⟨p48593, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p6076613 : Nat.Prime 6076613 :=
  certify_of_checks 6076613 2 [2,2,1519153] ⟨p2, ⟨p2, ⟨p1519153, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p6152191 : Nat.Prime 6152191 :=
  certify_of_checks 6152191 11 [2,3,5,11,103,181] ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p103, ⟨p181, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6613483 : Nat.Prime 6613483 :=
  certify_of_checks 6613483 2 [2,3,19,58013] ⟨p2, ⟨p3, ⟨p19, ⟨p58013, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p7995391 : Nat.Prime 7995391 :=
  certify_of_checks 7995391 3 [2,3,5,13,13,19,83] ⟨p2, ⟨p3, ⟨p5, ⟨p13, ⟨p13, ⟨p19, ⟨p83, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8528417 : Nat.Prime 8528417 :=
  certify_of_checks 8528417 3 [2,2,2,2,2,13,13,19,83] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p13, ⟨p13, ⟨p19, ⟨p83, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p9199543 : Nat.Prime 9199543 :=
  certify_of_checks 9199543 5 [2,3,11,139387] ⟨p2, ⟨p3, ⟨p11, ⟨p139387, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p10695389 : Nat.Prime 10695389 :=
  certify_of_checks 10695389 2 [2,2,11,243077] ⟨p2, ⟨p2, ⟨p11, ⟨p243077, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p11273579 : Nat.Prime 11273579 :=
  certify_of_checks 11273579 2 [2,5636789] ⟨p2, ⟨p5636789, True.intro⟩⟩ (by decide +kernel)
private theorem p20340911 : Nat.Prime 20340911 :=
  certify_of_checks 20340911 13 [2,5,863,2357] ⟨p2, ⟨p5, ⟨p863, ⟨p2357, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p24412447 : Nat.Prime 24412447 :=
  certify_of_checks 24412447 3 [2,3,3,1356247] ⟨p2, ⟨p3, ⟨p3, ⟨p1356247, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p26663183 : Nat.Prime 26663183 :=
  certify_of_checks 26663183 5 [2,7,13,43,3407] ⟨p2, ⟨p7, ⟨p13, ⟨p43, ⟨p3407, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p33554167 : Nat.Prime 33554167 :=
  certify_of_checks 33554167 3 [2,3,239,23399] ⟨p2, ⟨p3, ⟨p239, ⟨p23399, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p47143223 : Nat.Prime 47143223 :=
  certify_of_checks 47143223 5 [2,7,43,78311] ⟨p2, ⟨p7, ⟨p43, ⟨p78311, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p49217527 : Nat.Prime 49217527 :=
  certify_of_checks 49217527 5 [2,3,3,2734307] ⟨p2, ⟨p3, ⟨p3, ⟨p2734307, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p67346143 : Nat.Prime 67346143 :=
  certify_of_checks 67346143 3 [2,3,37,303361] ⟨p2, ⟨p3, ⟨p37, ⟨p303361, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p68694211 : Nat.Prime 68694211 :=
  certify_of_checks 68694211 3 [2,3,3,3,5,13,19571] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p5, ⟨p13, ⟨p19571, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p94286447 : Nat.Prime 94286447 :=
  certify_of_checks 94286447 5 [2,47143223] ⟨p2, ⟨p47143223, True.intro⟩⟩ (by decide +kernel)
private theorem p98435053 : Nat.Prime 98435053 :=
  certify_of_checks 98435053 5 [2,2,3,3,2734307] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p2734307, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p103394881 : Nat.Prime 103394881 :=
  certify_of_checks 103394881 13 [2,2,2,2,2,2,3,3,3,3,5,3989] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p3, ⟨p5, ⟨p3989, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p130042153 : Nat.Prime 130042153 :=
  certify_of_checks 130042153 7 [2,2,2,3,3,3,602047] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p602047, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p196870111 : Nat.Prime 196870111 :=
  certify_of_checks 196870111 6 [2,3,5,23,41,6959] ⟨p2, ⟨p3, ⟨p5, ⟨p23, ⟨p41, ⟨p6959, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p198712831 : Nat.Prime 198712831 :=
  certify_of_checks 198712831 12 [2,3,5,17,19,20507] ⟨p2, ⟨p3, ⟨p5, ⟨p17, ⟨p19, ⟨p20507, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p255852511 : Nat.Prime 255852511 :=
  certify_of_checks 255852511 3 [2,3,5,8528417] ⟨p2, ⟨p3, ⟨p5, ⟨p8528417, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p256954933 : Nat.Prime 256954933 :=
  certify_of_checks 256954933 2 [2,2,3,3,13,17,32297] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p13, ⟨p17, ⟨p32297, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p257239111 : Nat.Prime 257239111 :=
  certify_of_checks 257239111 15 [2,3,5,179,47903] ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p397425661 : Nat.Prime 397425661 :=
  certify_of_checks 397425661 2 [2,2,3,5,17,19,20507] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p17, ⟨p19, ⟨p20507, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p511705021 : Nat.Prime 511705021 :=
  certify_of_checks 511705021 2 [2,2,3,5,8528417] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p8528417, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p514478221 : Nat.Prime 514478221 :=
  certify_of_checks 514478221 2 [2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1023410041 : Nat.Prime 1023410041 :=
  certify_of_checks 1023410041 14 [2,2,2,3,5,8528417] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p8528417, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1028956441 : Nat.Prime 1028956441 :=
  certify_of_checks 1028956441 19 [2,2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1073733343 : Nat.Prime 1073733343 :=
  certify_of_checks 1073733343 6 [2,3,11,757,21491] ⟨p2, ⟨p3, ⟨p11, ⟨p757, ⟨p21491, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1077538303 : Nat.Prime 1077538303 :=
  certify_of_checks 1077538303 3 [2,3,3,3,3,3,17,41,3181] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p3, ⟨p3, ⟨p17, ⟨p41, ⟨p3181, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1451310461 : Nat.Prime 1451310461 :=
  certify_of_checks 1451310461 2 [2,2,5,4957,14639] ⟨p2, ⟨p2, ⟨p5, ⟨p4957, ⟨p14639, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2057912881 : Nat.Prime 2057912881 :=
  certify_of_checks 2057912881 11 [2,2,2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2147477503 : Nat.Prime 2147477503 :=
  certify_of_checks 2147477503 5 [2,3,17,17,71,17443] ⟨p2, ⟨p3, ⟨p17, ⟨p17, ⟨p71, ⟨p17443, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2147483647 : Nat.Prime 2147483647 :=
  certify_of_checks 2147483647 7 [2,3,3,7,11,31,151,331] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p11, ⟨p31, ⟨p151, ⟨p331, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2885156863 : Nat.Prime 2885156863 :=
  certify_of_checks 2885156863 5 [2,3,7,68694211] ⟨p2, ⟨p3, ⟨p7, ⟨p68694211, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p4115825761 : Nat.Prime 4115825761 :=
  certify_of_checks 4115825761 14 [2,2,2,2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4261412863 : Nat.Prime 4261412863 :=
  certify_of_checks 4261412863 5 [2,3,3,3,7,11273579] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p11273579, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8231651521 : Nat.Prime 8231651521 :=
  certify_of_checks 8231651521 13 [2,2,2,2,2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p10860336359 : Nat.Prime 10860336359 :=
  certify_of_checks 10860336359 11 [2,83,1753,37321] ⟨p2, ⟨p83, ⟨p1753, ⟨p37321, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p12499172863 : Nat.Prime 12499172863 :=
  certify_of_checks 12499172863 3 [2,3,11,79,157,15269] ⟨p2, ⟨p3, ⟨p11, ⟨p79, ⟨p157, ⟨p15269, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p12501251857 : Nat.Prime 12501251857 :=
  certify_of_checks 12501251857 7 [2,2,2,2,3,3,3,19,89,109,157] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p19, ⟨p89, ⟨p109, ⟨p157, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p100797496831 : Nat.Prime 100797496831 :=
  certify_of_checks 100797496831 6 [2,3,3,5,1481,756227] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p1481, ⟨p756227, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p100931600383 : Nat.Prime 100931600383 :=
  certify_of_checks 100931600383 5 [2,3,827,20340911] ⟨p2, ⟨p3, ⟨p827, ⟨p20340911, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p130996485247 : Nat.Prime 130996485247 :=
  certify_of_checks 130996485247 5 [2,3,11,13313,149087] ⟨p2, ⟨p3, ⟨p11, ⟨p13313, ⟨p149087, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p137422045183 : Nat.Prime 137422045183 :=
  certify_of_checks 137422045183 3 [2,3,859,26663183] ⟨p2, ⟨p3, ⟨p859, ⟨p26663183, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p137924900863 : Nat.Prime 137924900863 :=
  certify_of_checks 137924900863 3 [2,3,7,43,257,297161] ⟨p2, ⟨p3, ⟨p7, ⟨p43, ⟨p257, ⟨p297161, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p137924902783 : Nat.Prime 137924902783 :=
  certify_of_checks 137924902783 13 [2,3,3,347,2467,8951] ⟨p2, ⟨p3, ⟨p3, ⟨p347, ⟨p2467, ⟨p8951, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p149547771007 : Nat.Prime 149547771007 :=
  certify_of_checks 149547771007 3 [2,3,97,256954933] ⟨p2, ⟨p3, ⟨p97, ⟨p256954933, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p261992970493 : Nat.Prime 261992970493 :=
  certify_of_checks 261992970493 2 [2,2,3,11,13313,149087] ⟨p2, ⟨p2, ⟨p3, ⟨p11, ⟨p13313, ⟨p149087, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p274842779647 : Nat.Prime 274842779647 :=
  certify_of_checks 274842779647 6 [2,3,97,7001,67453] ⟨p2, ⟨p3, ⟨p97, ⟨p7001, ⟨p67453, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p299095542013 : Nat.Prime 299095542013 :=
  certify_of_checks 299095542013 2 [2,2,3,97,256954933] ⟨p2, ⟨p2, ⟨p3, ⟨p97, ⟨p256954933, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p369300078463 : Nat.Prime 369300078463 :=
  certify_of_checks 369300078463 3 [2,3,7,1447,6076613] ⟨p2, ⟨p3, ⟨p7, ⟨p1447, ⟨p6076613, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p400040059423 : Nat.Prime 400040059423 :=
  certify_of_checks 400040059423 6 [2,3,47,73,653,29759] ⟨p2, ⟨p3, ⟨p47, ⟨p73, ⟨p653, ⟨p29759, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p651557299693 : Nat.Prime 651557299693 :=
  certify_of_checks 651557299693 2 [2,2,3,13,379,379,29077] ⟨p2, ⟨p2, ⟨p3, ⟨p13, ⟨p379, ⟨p379, ⟨p29077, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p807452803063 : Nat.Prime 807452803063 :=
  certify_of_checks 807452803063 3 [2,3,3,557,1973,40819] ⟨p2, ⟨p3, ⟨p3, ⟨p557, ⟨p1973, ⟨p40819, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1053651394687 : Nat.Prime 1053651394687 :=
  certify_of_checks 1053651394687 11 [2,3,11,11,1451310461] ⟨p2, ⟨p3, ⟨p11, ⟨p11, ⟨p1451310461, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1099376361463 : Nat.Prime 1099376361463 :=
  certify_of_checks 1099376361463 3 [2,3,1409,130042153] ⟨p2, ⟨p3, ⟨p1409, ⟨p130042153, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1599894126463 : Nat.Prime 1599894126463 :=
  certify_of_checks 1599894126463 6 [2,3,23,1753,6613483] ⟨p2, ⟨p3, ⟨p23, ⟨p1753, ⟨p6613483, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2392764336103 : Nat.Prime 2392764336103 :=
  certify_of_checks 2392764336103 3 [2,3,7,19,29,103394881] ⟨p2, ⟨p3, ⟨p7, ⟨p19, ⟨p29, ⟨p103394881, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3255711014911 : Nat.Prime 3255711014911 :=
  certify_of_checks 3255711014911 6 [2,3,5,1151,94286447] ⟨p2, ⟨p3, ⟨p5, ⟨p1151, ⟨p94286447, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4191887527903 : Nat.Prime 4191887527903 :=
  certify_of_checks 4191887527903 5 [2,3,3,3,23,21683,155657] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p23, ⟨p21683, ⟨p155657, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6451039797247 : Nat.Prime 6451039797247 :=
  certify_of_checks 6451039797247 5 [2,3,3,3,11,10860336359] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p11, ⟨p10860336359, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6459622424503 : Nat.Prime 6459622424503 :=
  certify_of_checks 6459622424503 12 [2,3,13,43,61,137,317,727] ⟨p2, ⟨p3, ⟨p13, ⟨p43, ⟨p61, ⟨p137, ⟨p317, ⟨p727, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6511422029821 : Nat.Prime 6511422029821 :=
  certify_of_checks 6511422029821 2 [2,2,3,5,1151,94286447] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p1151, ⟨p94286447, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8795010891703 : Nat.Prime 8795010891703 :=
  certify_of_checks 8795010891703 3 [2,3,7,7,2797,10695389] ⟨p2, ⟨p3, ⟨p7, ⟨p7, ⟨p2797, ⟨p10695389, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8796067856383 : Nat.Prime 8796067856383 :=
  certify_of_checks 8796067856383 3 [2,3,37,11719,3380999] ⟨p2, ⟨p3, ⟨p37, ⟨p11719, ⟨p3380999, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p35184094183423 : Nat.Prime 35184094183423 :=
  certify_of_checks 35184094183423 6 [2,3,3,3,651557299693] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p651557299693, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

private def s0 := start
private def w0 : List Nat := []
private theorem r0 : Run s0 w0 := .root

private def s1 := next s0 47 4 1 (∅ : Finset Nat)
private def w1 := 47 :: w0
private theorem r1 : Run s1 w1 :=
  Run.step (k := 4) (j := 1) (U := ∅) r0 p47 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s2 := next s1 61 1 0 ({31} : Finset Nat)
private def w2 := 61 :: w1
private theorem r2 : Run s2 w2 :=
  Run.step (k := 1) (j := 0) (U := {31}) r1 p61 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s3 := next s2 127 7 0 (∅ : Finset Nat)
private def w3 := 127 :: w2
private theorem r3 : Run s3 w3 :=
  Run.step (k := 7) (j := 0) (U := ∅) r2 p127 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s4 := next s3 151 3 0 ({19} : Finset Nat)
private def w4 := 151 :: w3
private theorem r4 : Run s4 w4 :=
  Run.step (k := 3) (j := 0) (U := {19}) r3 p151 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s5 := next s4 191 6 1 (∅ : Finset Nat)
private def w5 := 191 :: w4
private theorem r5 : Run s5 w5 :=
  Run.step (k := 6) (j := 1) (U := ∅) r4 p191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def base191 := s5
def prefix191 := w5
private def t5 : List Nat := []
private theorem h5 : Tail s5 s5 t5 := .nil

theorem coordinates191 : base191.remaining = 41 ∧ base191.floor = 191
    ∧ base191.threes = 0 ∧ base191.scale = 2^45
    ∧ base191.support = ({13,43,47,61,127,151,191} : Finset Nat) := by decide +kernel

private def s6 := next s5 4831 5 0 ({151} : Finset Nat)
private def t6 := 4831 :: t5
private theorem h6 : Tail s5 s6 t6 :=
  Tail.step (k := 5) (j := 0) (U := {151}) h5 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s7 := next s6 5503 7 0 ({43} : Finset Nat)
private def t7 := 5503 :: t6
private theorem h7 : Tail s5 s7 t7 :=
  Tail.step (k := 7) (j := 0) (U := {43}) h6 p5503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s8 := next s7 8191 13 0 (∅ : Finset Nat)
private def t8 := 8191 :: t7
private theorem h8 : Tail s5 s8 t8 :=
  Tail.step (k := 13) (j := 0) (U := ∅) h7 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s9 := next s8 131071 17 0 (∅ : Finset Nat)
private def t9 := 131071 :: t8
private theorem h9 : Tail s5 s9 t9 :=
  Tail.step (k := 17) (j := 0) (U := ∅) h8 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s10 := next s9 154591 5 0 ({4831} : Finset Nat)
private def t10 := 154591 :: t9
private theorem h10 : Tail s5 s10 t10 :=
  Tail.step (k := 5) (j := 0) (U := {4831}) h9 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s11 := next s10 262111 5 0 ({8191} : Finset Nat)
private def t11 := 262111 :: t10
private theorem h11 : Tail s5 s11 t11 :=
  Tail.step (k := 5) (j := 0) (U := {8191}) h10 p262111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s12 := next s11 388111 4 0 ({127,191} : Finset Nat)
private def t12 := 388111 :: t11
private theorem h12 : Tail s5 s12 t12 :=
  Tail.step (k := 4) (j := 0) (U := {127,191}) h11 p388111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s13 := next s12 524221 1 0 ({262111} : Finset Nat)
private def t13 := 524221 :: t12
private theorem h13 : Tail s5 s13 t13 :=
  Tail.step (k := 1) (j := 0) (U := {262111}) h12 p524221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s14 := next s13 524287 19 0 (∅ : Finset Nat)
private def t14 := 524287 :: t13
private theorem h14 : Tail s5 s14 t14 :=
  Tail.step (k := 19) (j := 0) (U := ∅) h13 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s15 := next s14 770047 14 0 ({47} : Finset Nat)
private def t15 := 770047 :: t14
private theorem h15 : Tail s5 s15 t15 :=
  Tail.step (k := 14) (j := 0) (U := {47}) h14 p770047 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s16 := next s15 1048573 1 0 ({524287} : Finset Nat)
private def t16 := 1048573 :: t15
private theorem h16 : Tail s5 s16 t16 :=
  Tail.step (k := 1) (j := 0) (U := {524287}) h15 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s17 := next s16 1236727 3 0 ({154591} : Finset Nat)
private def t17 := 1236727 :: t16
private theorem h17 : Tail s5 s17 t17 :=
  Tail.step (k := 3) (j := 0) (U := {154591}) h16 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s18 := next s17 2473453 1 0 ({1236727} : Finset Nat)
private def t18 := 2473453 :: t17
private theorem h18 : Tail s5 s18 t18 :=
  Tail.step (k := 1) (j := 0) (U := {1236727}) h17 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s19 := next s18 4194271 5 0 ({131071} : Finset Nat)
private def t19 := 4194271 :: t18
private theorem h19 : Tail s5 s19 t19 :=
  Tail.step (k := 5) (j := 0) (U := {131071}) h18 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s20 := next s19 7995391 17 0 ({61} : Finset Nat)
private def t20 := 7995391 :: t19
private theorem h20 : Tail s5 s20 t20 :=
  Tail.step (k := 17) (j := 0) (U := {61}) h19 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s21 := next s20 33554167 3 0 ({4194271} : Finset Nat)
private def t21 := 33554167 :: t20
private theorem h21 : Tail s5 s21 t21 :=
  Tail.step (k := 3) (j := 0) (U := {4194271}) h20 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s22 := next s21 198712831 9 0 ({388111} : Finset Nat)
private def t22 := 198712831 :: t21
private theorem h22 : Tail s5 s22 t22 :=
  Tail.step (k := 9) (j := 0) (U := {388111}) h21 p198712831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s23 := next s22 255852511 5 0 ({7995391} : Finset Nat)
private def t23 := 255852511 :: t22
private theorem h23 : Tail s5 s23 t23 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h22 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s24 := next s23 257239111 3 0 ({13,2473453} : Finset Nat)
private def t24 := 257239111 :: t23
private theorem h24 : Tail s5 s24 t24 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h23 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s25 := next s24 397425661 1 0 ({198712831} : Finset Nat)
private def t25 := 397425661 :: t24
private theorem h25 : Tail s5 s25 t25 :=
  Tail.step (k := 1) (j := 0) (U := {198712831}) h24 p397425661 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s26 := next s25 511705021 1 0 ({255852511} : Finset Nat)
private def t26 := 511705021 :: t25
private theorem h26 : Tail s5 s26 t26 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h25 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s27 := next s26 514478221 1 0 ({257239111} : Finset Nat)
private def t27 := 514478221 :: t26
private theorem h27 : Tail s5 s27 t27 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h26 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s28 := next s27 1023410041 1 0 ({511705021} : Finset Nat)
private def t28 := 1023410041 :: t27
private theorem h28 : Tail s5 s28 t28 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h27 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s29 := next s28 1028956441 1 0 ({514478221} : Finset Nat)
private def t29 := 1028956441 :: t28
private theorem h29 : Tail s5 s29 t29 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h28 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s30 := next s29 1073733343 5 0 ({33554167} : Finset Nat)
private def t30 := 1073733343 :: t29
private theorem h30 : Tail s5 s30 t30 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h29 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s31 := next s30 2057912881 1 0 ({1028956441} : Finset Nat)
private def t31 := 2057912881 :: t30
private theorem h31 : Tail s5 s31 t31 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h30 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s32 := next s31 2147477503 11 0 ({1048573} : Finset Nat)
private def t32 := 2147477503 :: t31
private theorem h32 : Tail s5 s32 t32 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h31 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s33 := next s32 2147483647 31 0 (∅ : Finset Nat)
private def t33 := 2147483647 :: t32
private theorem h33 : Tail s5 s33 t33 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h32 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s34 := next s33 2885156863 19 0 ({5503} : Finset Nat)
private def t34 := 2885156863 :: t33
private theorem h34 : Tail s5 s34 t34 :=
  Tail.step (k := 19) (j := 0) (U := {5503}) h33 p2885156863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s35 := next s34 4115825761 1 0 ({2057912881} : Finset Nat)
private def t35 := 4115825761 :: t34
private theorem h35 : Tail s5 s35 t35 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h34 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s36 := next s35 8231651521 1 0 ({4115825761} : Finset Nat)
private def t36 := 8231651521 :: t35
private theorem h36 : Tail s5 s36 t36 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h35 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s37 := next s36 100931600383 17 0 ({770047} : Finset Nat)
private def t37 := 100931600383 :: t36
private theorem h37 : Tail s5 s37 t37 :=
  Tail.step (k := 17) (j := 0) (U := {770047}) h36 p100931600383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s38 := next s37 130996485247 7 0 ({1023410041} : Finset Nat)
private def t38 := 130996485247 :: t37
private theorem h38 : Tail s5 s38 t38 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h37 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s39 := next s38 261992970493 1 0 ({130996485247} : Finset Nat)
private def t39 := 261992970493 :: t38
private theorem h39 : Tail s5 s39 t39 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h38 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s40 := next s39 274842779647 19 0 ({524221} : Finset Nat)
private def t40 := 274842779647 :: t39
private theorem h40 : Tail s5 s40 t40 :=
  Tail.step (k := 19) (j := 0) (U := {524221}) h39 p274842779647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s41 := next s40 369300078463 7 0 ({2885156863} : Finset Nat)
private def t41 := 369300078463 :: t40
private theorem h41 : Tail s5 s41 t41 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h40 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s42 := next s41 807452803063 3 0 ({100931600383} : Finset Nat)
private def t42 := 807452803063 :: t41
private theorem h42 : Tail s5 s42 t42 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h41 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s43 := next s42 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t43 := 1053651394687 :: t42
private theorem h43 : Tail s5 s43 t43 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h42 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s44 := next s43 3255711014911 13 0 ({397425661} : Finset Nat)
private def t44 := 3255711014911 :: t43
private theorem h44 : Tail s5 s44 t44 :=
  Tail.step (k := 13) (j := 0) (U := {397425661}) h43 p3255711014911 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s45 := next s44 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t45 := 6459622424503 :: t44
private theorem h45 : Tail s5 s45 t45 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h44 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s46 := next s45 6511422029821 1 0 ({3255711014911} : Finset Nat)
private def t46 := 6511422029821 :: t45
private theorem h46 : Tail s5 s46 t46 :=
  Tail.step (k := 1) (j := 0) (U := {3255711014911}) h45 p6511422029821 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s47 := next s10 388111 4 0 ({127,191} : Finset Nat)
private def t47 := 388111 :: t10
private theorem h47 : Tail s5 s47 t47 :=
  Tail.step (k := 4) (j := 0) (U := {127,191}) h10 p388111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s48 := next s47 524287 19 0 (∅ : Finset Nat)
private def t48 := 524287 :: t47
private theorem h48 : Tail s5 s48 t48 :=
  Tail.step (k := 19) (j := 0) (U := ∅) h47 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s49 := next s48 770047 14 0 ({47} : Finset Nat)
private def t49 := 770047 :: t48
private theorem h49 : Tail s5 s49 t49 :=
  Tail.step (k := 14) (j := 0) (U := {47}) h48 p770047 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s50 := next s49 1048447 7 0 ({8191} : Finset Nat)
private def t50 := 1048447 :: t49
private theorem h50 : Tail s5 s50 t50 :=
  Tail.step (k := 7) (j := 0) (U := {8191}) h49 p1048447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s51 := next s50 1048573 1 0 ({524287} : Finset Nat)
private def t51 := 1048573 :: t50
private theorem h51 : Tail s5 s51 t51 :=
  Tail.step (k := 1) (j := 0) (U := {524287}) h50 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s52 := next s51 1236727 3 0 ({154591} : Finset Nat)
private def t52 := 1236727 :: t51
private theorem h52 : Tail s5 s52 t52 :=
  Tail.step (k := 3) (j := 0) (U := {154591}) h51 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s53 := next s52 2473453 1 0 ({1236727} : Finset Nat)
private def t53 := 2473453 :: t52
private theorem h53 : Tail s5 s53 t53 :=
  Tail.step (k := 1) (j := 0) (U := {1236727}) h52 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s54 := next s53 4194271 5 0 ({131071} : Finset Nat)
private def t54 := 4194271 :: t53
private theorem h54 : Tail s5 s54 t54 :=
  Tail.step (k := 5) (j := 0) (U := {131071}) h53 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s55 := next s54 7995391 17 0 ({61} : Finset Nat)
private def t55 := 7995391 :: t54
private theorem h55 : Tail s5 s55 t55 :=
  Tail.step (k := 17) (j := 0) (U := {61}) h54 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s56 := next s55 33554167 3 0 ({4194271} : Finset Nat)
private def t56 := 33554167 :: t55
private theorem h56 : Tail s5 s56 t56 :=
  Tail.step (k := 3) (j := 0) (U := {4194271}) h55 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s57 := next s56 198712831 9 0 ({388111} : Finset Nat)
private def t57 := 198712831 :: t56
private theorem h57 : Tail s5 s57 t57 :=
  Tail.step (k := 9) (j := 0) (U := {388111}) h56 p198712831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s58 := next s57 255852511 5 0 ({7995391} : Finset Nat)
private def t58 := 255852511 :: t57
private theorem h58 : Tail s5 s58 t58 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h57 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s59 := next s58 257239111 3 0 ({13,2473453} : Finset Nat)
private def t59 := 257239111 :: t58
private theorem h59 : Tail s5 s59 t59 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h58 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s60 := next s59 397425661 1 0 ({198712831} : Finset Nat)
private def t60 := 397425661 :: t59
private theorem h60 : Tail s5 s60 t60 :=
  Tail.step (k := 1) (j := 0) (U := {198712831}) h59 p397425661 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s61 := next s60 511705021 1 0 ({255852511} : Finset Nat)
private def t61 := 511705021 :: t60
private theorem h61 : Tail s5 s61 t61 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h60 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s62 := next s61 514478221 1 0 ({257239111} : Finset Nat)
private def t62 := 514478221 :: t61
private theorem h62 : Tail s5 s62 t62 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h61 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s63 := next s62 1023410041 1 0 ({511705021} : Finset Nat)
private def t63 := 1023410041 :: t62
private theorem h63 : Tail s5 s63 t63 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h62 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s64 := next s63 1028956441 1 0 ({514478221} : Finset Nat)
private def t64 := 1028956441 :: t63
private theorem h64 : Tail s5 s64 t64 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h63 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s65 := next s64 1073733343 5 0 ({33554167} : Finset Nat)
private def t65 := 1073733343 :: t64
private theorem h65 : Tail s5 s65 t65 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h64 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s66 := next s65 2057912881 1 0 ({1028956441} : Finset Nat)
private def t66 := 2057912881 :: t65
private theorem h66 : Tail s5 s66 t66 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h65 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s67 := next s66 2147477503 11 0 ({1048573} : Finset Nat)
private def t67 := 2147477503 :: t66
private theorem h67 : Tail s5 s67 t67 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h66 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s68 := next s67 2147483647 31 0 (∅ : Finset Nat)
private def t68 := 2147483647 :: t67
private theorem h68 : Tail s5 s68 t68 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h67 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s69 := next s68 2885156863 19 0 ({5503} : Finset Nat)
private def t69 := 2885156863 :: t68
private theorem h69 : Tail s5 s69 t69 :=
  Tail.step (k := 19) (j := 0) (U := {5503}) h68 p2885156863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s70 := next s69 4115825761 1 0 ({2057912881} : Finset Nat)
private def t70 := 4115825761 :: t69
private theorem h70 : Tail s5 s70 t70 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h69 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s71 := next s70 8231651521 1 0 ({4115825761} : Finset Nat)
private def t71 := 8231651521 :: t70
private theorem h71 : Tail s5 s71 t71 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h70 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s72 := next s71 100931600383 17 0 ({770047} : Finset Nat)
private def t72 := 100931600383 :: t71
private theorem h72 : Tail s5 s72 t72 :=
  Tail.step (k := 17) (j := 0) (U := {770047}) h71 p100931600383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s73 := next s72 130996485247 7 0 ({1023410041} : Finset Nat)
private def t73 := 130996485247 :: t72
private theorem h73 : Tail s5 s73 t73 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h72 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s74 := next s73 137422045183 17 0 ({1048447} : Finset Nat)
private def t74 := 137422045183 :: t73
private theorem h74 : Tail s5 s74 t74 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h73 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s75 := next s74 261992970493 1 0 ({130996485247} : Finset Nat)
private def t75 := 261992970493 :: t74
private theorem h75 : Tail s5 s75 t75 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h74 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s76 := next s75 369300078463 7 0 ({2885156863} : Finset Nat)
private def t76 := 369300078463 :: t75
private theorem h76 : Tail s5 s76 t76 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h75 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s77 := next s76 807452803063 3 0 ({100931600383} : Finset Nat)
private def t77 := 807452803063 :: t76
private theorem h77 : Tail s5 s77 t77 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h76 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s78 := next s77 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t78 := 1053651394687 :: t77
private theorem h78 : Tail s5 s78 t78 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h77 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s79 := next s78 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t79 := 1099376361463 :: t78
private theorem h79 : Tail s5 s79 t79 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h78 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s80 := next s79 3255711014911 13 0 ({397425661} : Finset Nat)
private def t80 := 3255711014911 :: t79
private theorem h80 : Tail s5 s80 t80 :=
  Tail.step (k := 13) (j := 0) (U := {397425661}) h79 p3255711014911 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s81 := next s80 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t81 := 6459622424503 :: t80
private theorem h81 : Tail s5 s81 t81 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h80 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s82 := next s81 6511422029821 1 0 ({3255711014911} : Finset Nat)
private def t82 := 6511422029821 :: t81
private theorem h82 : Tail s5 s82 t82 :=
  Tail.step (k := 1) (j := 0) (U := {3255711014911}) h81 p6511422029821 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s83 := next s38 274842779647 19 0 ({524221} : Finset Nat)
private def t83 := 274842779647 :: t38
private theorem h83 : Tail s5 s83 t83 :=
  Tail.step (k := 19) (j := 0) (U := {524221}) h38 p274842779647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s84 := next s83 369300078463 7 0 ({2885156863} : Finset Nat)
private def t84 := 369300078463 :: t83
private theorem h84 : Tail s5 s84 t84 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h83 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s85 := next s84 807452803063 3 0 ({100931600383} : Finset Nat)
private def t85 := 807452803063 :: t84
private theorem h85 : Tail s5 s85 t85 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h84 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s86 := next s85 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t86 := 1053651394687 :: t85
private theorem h86 : Tail s5 s86 t86 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h85 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s87 := next s86 3255711014911 13 0 ({397425661} : Finset Nat)
private def t87 := 3255711014911 :: t86
private theorem h87 : Tail s5 s87 t87 :=
  Tail.step (k := 13) (j := 0) (U := {397425661}) h86 p3255711014911 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s88 := next s87 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t88 := 4191887527903 :: t87
private theorem h88 : Tail s5 s88 t88 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h87 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s89 := next s88 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t89 := 6459622424503 :: t88
private theorem h89 : Tail s5 s89 t89 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h88 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s90 := next s89 6511422029821 1 0 ({3255711014911} : Finset Nat)
private def t90 := 6511422029821 :: t89
private theorem h90 : Tail s5 s90 t90 :=
  Tail.step (k := 1) (j := 0) (U := {3255711014911}) h89 p6511422029821 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s91 := next s74 369300078463 7 0 ({2885156863} : Finset Nat)
private def t91 := 369300078463 :: t74
private theorem h91 : Tail s5 s91 t91 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h74 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s92 := next s91 807452803063 3 0 ({100931600383} : Finset Nat)
private def t92 := 807452803063 :: t91
private theorem h92 : Tail s5 s92 t92 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h91 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s93 := next s92 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t93 := 1053651394687 :: t92
private theorem h93 : Tail s5 s93 t93 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h92 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s94 := next s93 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t94 := 1099376361463 :: t93
private theorem h94 : Tail s5 s94 t94 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h93 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s95 := next s94 3255711014911 13 0 ({397425661} : Finset Nat)
private def t95 := 3255711014911 :: t94
private theorem h95 : Tail s5 s95 t95 :=
  Tail.step (k := 13) (j := 0) (U := {397425661}) h94 p3255711014911 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s96 := next s95 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t96 := 4191887527903 :: t95
private theorem h96 : Tail s5 s96 t96 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h95 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s97 := next s96 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t97 := 6459622424503 :: t96
private theorem h97 : Tail s5 s97 t97 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h96 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s98 := next s97 6511422029821 1 0 ({3255711014911} : Finset Nat)
private def t98 := 6511422029821 :: t97
private theorem h98 : Tail s5 s98 t98 :=
  Tail.step (k := 1) (j := 0) (U := {3255711014911}) h97 p6511422029821 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s99 := next s4 257 1 1 ({43} : Finset Nat)
private def w99 := 257 :: w4
private theorem r99 : Run s99 w99 :=
  Run.step (k := 1) (j := 1) (U := {43}) r4 p257 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def base257 := s99
def prefix257 := w99
private def t99 : List Nat := []
private theorem h99 : Tail s99 s99 t99 := .nil

theorem coordinates257 : base257.remaining = 41 ∧ base257.floor = 257
    ∧ base257.threes = 0 ∧ base257.scale = 2^40
    ∧ base257.support = ({13,47,61,127,151,257} : Finset Nat) := by decide +kernel

private def s100 := next s99 751 4 0 ({47} : Finset Nat)
private def t100 := 751 :: t99
private theorem h100 : Tail s99 s100 t100 :=
  Tail.step (k := 4) (j := 0) (U := {47}) h99 p751 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s101 := next s100 4111 4 0 ({257} : Finset Nat)
private def t101 := 4111 :: t100
private theorem h101 : Tail s99 s101 t101 :=
  Tail.step (k := 4) (j := 0) (U := {257}) h100 p4111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s102 := next s101 4831 5 0 ({151} : Finset Nat)
private def t102 := 4831 :: t101
private theorem h102 : Tail s99 s102 t102 :=
  Tail.step (k := 5) (j := 0) (U := {151}) h101 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s103 := next s102 8191 13 0 (∅ : Finset Nat)
private def t103 := 8191 :: t102
private theorem h103 : Tail s99 s103 t103 :=
  Tail.step (k := 13) (j := 0) (U := ∅) h102 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s104 := next s103 8221 1 0 ({4111} : Finset Nat)
private def t104 := 8221 :: t103
private theorem h104 : Tail s99 s104 t104 :=
  Tail.step (k := 1) (j := 0) (U := {4111}) h103 p8221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s105 := next s104 131071 17 0 (∅ : Finset Nat)
private def t105 := 131071 :: t104
private theorem h105 : Tail s99 s105 t105 :=
  Tail.step (k := 17) (j := 0) (U := ∅) h104 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s106 := next s105 154591 5 0 ({4831} : Finset Nat)
private def t106 := 154591 :: t105
private theorem h106 : Tail s99 s106 t106 :=
  Tail.step (k := 5) (j := 0) (U := {4831}) h105 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s107 := next s106 263071 5 0 ({8221} : Finset Nat)
private def t107 := 263071 :: t106
private theorem h107 : Tail s99 s107 t107 :=
  Tail.step (k := 5) (j := 0) (U := {8221}) h106 p263071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s108 := next s107 524287 19 0 (∅ : Finset Nat)
private def t108 := 524287 :: t107
private theorem h108 : Tail s99 s108 t108 :=
  Tail.step (k := 19) (j := 0) (U := ∅) h107 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s109 := next s108 1048447 7 0 ({8191} : Finset Nat)
private def t109 := 1048447 :: t108
private theorem h109 : Tail s99 s109 t109 :=
  Tail.step (k := 7) (j := 0) (U := {8191}) h108 p1048447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s110 := next s109 1048573 1 0 ({524287} : Finset Nat)
private def t110 := 1048573 :: t109
private theorem h110 : Tail s99 s110 t110 :=
  Tail.step (k := 1) (j := 0) (U := {524287}) h109 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s111 := next s110 1236727 3 0 ({154591} : Finset Nat)
private def t111 := 1236727 :: t110
private theorem h111 : Tail s99 s111 t111 :=
  Tail.step (k := 3) (j := 0) (U := {154591}) h110 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s112 := next s111 2104567 3 0 ({263071} : Finset Nat)
private def t112 := 2104567 :: t111
private theorem h112 : Tail s99 s112 t112 :=
  Tail.step (k := 3) (j := 0) (U := {263071}) h111 p2104567 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s113 := next s112 2473453 1 0 ({1236727} : Finset Nat)
private def t113 := 2473453 :: t112
private theorem h113 : Tail s99 s113 t113 :=
  Tail.step (k := 1) (j := 0) (U := {1236727}) h112 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s114 := next s113 4194271 5 0 ({131071} : Finset Nat)
private def t114 := 4194271 :: t113
private theorem h114 : Tail s99 s114 t114 :=
  Tail.step (k := 5) (j := 0) (U := {131071}) h113 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s115 := next s114 6152191 13 0 ({751} : Finset Nat)
private def t115 := 6152191 :: t114
private theorem h115 : Tail s99 s115 t115 :=
  Tail.step (k := 13) (j := 0) (U := {751}) h114 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s116 := next s115 7995391 17 0 ({61} : Finset Nat)
private def t116 := 7995391 :: t115
private theorem h116 : Tail s99 s116 t116 :=
  Tail.step (k := 17) (j := 0) (U := {61}) h115 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s117 := next s116 33554167 3 0 ({4194271} : Finset Nat)
private def t117 := 33554167 :: t116
private theorem h117 : Tail s99 s117 t117 :=
  Tail.step (k := 3) (j := 0) (U := {4194271}) h116 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s118 := next s117 49217527 3 0 ({6152191} : Finset Nat)
private def t118 := 49217527 :: t117
private theorem h118 : Tail s99 s118 t118 :=
  Tail.step (k := 3) (j := 0) (U := {6152191}) h117 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s119 := next s118 67346143 5 0 ({2104567} : Finset Nat)
private def t119 := 67346143 :: t118
private theorem h119 : Tail s99 s119 t119 :=
  Tail.step (k := 5) (j := 0) (U := {2104567}) h118 p67346143 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s120 := next s119 98435053 1 0 ({49217527} : Finset Nat)
private def t120 := 98435053 :: t119
private theorem h120 : Tail s99 s120 t120 :=
  Tail.step (k := 1) (j := 0) (U := {49217527}) h119 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s121 := next s120 255852511 5 0 ({7995391} : Finset Nat)
private def t121 := 255852511 :: t120
private theorem h121 : Tail s99 s121 t121 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h120 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s122 := next s121 257239111 3 0 ({13,2473453} : Finset Nat)
private def t122 := 257239111 :: t121
private theorem h122 : Tail s99 s122 t122 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h121 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s123 := next s122 511705021 1 0 ({255852511} : Finset Nat)
private def t123 := 511705021 :: t122
private theorem h123 : Tail s99 s123 t123 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h122 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s124 := next s123 514478221 1 0 ({257239111} : Finset Nat)
private def t124 := 514478221 :: t123
private theorem h124 : Tail s99 s124 t124 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h123 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s125 := next s124 1023410041 1 0 ({511705021} : Finset Nat)
private def t125 := 1023410041 :: t124
private theorem h125 : Tail s99 s125 t125 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h124 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s126 := next s125 1028956441 1 0 ({514478221} : Finset Nat)
private def t126 := 1028956441 :: t125
private theorem h126 : Tail s99 s126 t126 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h125 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s127 := next s126 1073733343 5 0 ({33554167} : Finset Nat)
private def t127 := 1073733343 :: t126
private theorem h127 : Tail s99 s127 t127 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h126 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s128 := next s127 2057912881 1 0 ({1028956441} : Finset Nat)
private def t128 := 2057912881 :: t127
private theorem h128 : Tail s99 s128 t128 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h127 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s129 := next s128 2147477503 11 0 ({1048573} : Finset Nat)
private def t129 := 2147477503 :: t128
private theorem h129 : Tail s99 s129 t129 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h128 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s130 := next s129 2147483647 31 0 (∅ : Finset Nat)
private def t130 := 2147483647 :: t129
private theorem h130 : Tail s99 s130 t130 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h129 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s131 := next s130 4115825761 1 0 ({2057912881} : Finset Nat)
private def t131 := 4115825761 :: t130
private theorem h131 : Tail s99 s131 t131 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h130 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s132 := next s131 4261412863 25 0 ({127} : Finset Nat)
private def t132 := 4261412863 :: t131
private theorem h132 : Tail s99 s132 t132 :=
  Tail.step (k := 25) (j := 0) (U := {127}) h131 p4261412863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s133 := next s132 8231651521 1 0 ({4115825761} : Finset Nat)
private def t133 := 8231651521 :: t132
private theorem h133 : Tail s99 s133 t133 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h132 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s134 := next s133 130996485247 7 0 ({1023410041} : Finset Nat)
private def t134 := 130996485247 :: t133
private theorem h134 : Tail s99 s134 t134 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h133 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s135 := next s134 137422045183 17 0 ({1048447} : Finset Nat)
private def t135 := 137422045183 :: t134
private theorem h135 : Tail s99 s135 t135 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h134 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s136 := next s135 137924900863 11 0 ({67346143} : Finset Nat)
private def t136 := 137924900863 :: t135
private theorem h136 : Tail s99 s136 t136 :=
  Tail.step (k := 11) (j := 0) (U := {67346143}) h135 p137924900863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s137 := next s136 261992970493 1 0 ({130996485247} : Finset Nat)
private def t137 := 261992970493 :: t136
private theorem h137 : Tail s99 s137 t137 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h136 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s138 := next s137 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t138 := 1053651394687 :: t137
private theorem h138 : Tail s99 s138 t138 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h137 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s139 := next s138 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t139 := 1099376361463 :: t138
private theorem h139 : Tail s99 s139 t139 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h138 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s140 := next s139 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t140 := 8795010891703 :: t139
private theorem h140 : Tail s99 s140 t140 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h139 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s141 := next s118 98435053 1 0 ({49217527} : Finset Nat)
private def t141 := 98435053 :: t118
private theorem h141 : Tail s99 s141 t141 :=
  Tail.step (k := 1) (j := 0) (U := {49217527}) h118 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s142 := next s141 255852511 5 0 ({7995391} : Finset Nat)
private def t142 := 255852511 :: t141
private theorem h142 : Tail s99 s142 t142 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h141 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s143 := next s142 257239111 3 0 ({13,2473453} : Finset Nat)
private def t143 := 257239111 :: t142
private theorem h143 : Tail s99 s143 t143 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h142 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s144 := next s143 511705021 1 0 ({255852511} : Finset Nat)
private def t144 := 511705021 :: t143
private theorem h144 : Tail s99 s144 t144 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h143 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s145 := next s144 514478221 1 0 ({257239111} : Finset Nat)
private def t145 := 514478221 :: t144
private theorem h145 : Tail s99 s145 t145 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h144 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s146 := next s145 1023410041 1 0 ({511705021} : Finset Nat)
private def t146 := 1023410041 :: t145
private theorem h146 : Tail s99 s146 t146 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h145 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s147 := next s146 1028956441 1 0 ({514478221} : Finset Nat)
private def t147 := 1028956441 :: t146
private theorem h147 : Tail s99 s147 t147 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h146 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s148 := next s147 1073733343 5 0 ({33554167} : Finset Nat)
private def t148 := 1073733343 :: t147
private theorem h148 : Tail s99 s148 t148 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h147 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s149 := next s148 1077538303 9 0 ({2104567} : Finset Nat)
private def t149 := 1077538303 :: t148
private theorem h149 : Tail s99 s149 t149 :=
  Tail.step (k := 9) (j := 0) (U := {2104567}) h148 p1077538303 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s150 := next s149 2057912881 1 0 ({1028956441} : Finset Nat)
private def t150 := 2057912881 :: t149
private theorem h150 : Tail s99 s150 t150 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h149 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s151 := next s150 2147477503 11 0 ({1048573} : Finset Nat)
private def t151 := 2147477503 :: t150
private theorem h151 : Tail s99 s151 t151 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h150 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s152 := next s151 2147483647 31 0 (∅ : Finset Nat)
private def t152 := 2147483647 :: t151
private theorem h152 : Tail s99 s152 t152 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h151 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s153 := next s152 4115825761 1 0 ({2057912881} : Finset Nat)
private def t153 := 4115825761 :: t152
private theorem h153 : Tail s99 s153 t153 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h152 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s154 := next s153 4261412863 25 0 ({127} : Finset Nat)
private def t154 := 4261412863 :: t153
private theorem h154 : Tail s99 s154 t154 :=
  Tail.step (k := 25) (j := 0) (U := {127}) h153 p4261412863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s155 := next s154 8231651521 1 0 ({4115825761} : Finset Nat)
private def t155 := 8231651521 :: t154
private theorem h155 : Tail s99 s155 t155 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h154 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s156 := next s155 130996485247 7 0 ({1023410041} : Finset Nat)
private def t156 := 130996485247 :: t155
private theorem h156 : Tail s99 s156 t156 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h155 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s157 := next s156 137422045183 17 0 ({1048447} : Finset Nat)
private def t157 := 137422045183 :: t156
private theorem h157 : Tail s99 s157 t157 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h156 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s158 := next s157 137924902783 7 0 ({1077538303} : Finset Nat)
private def t158 := 137924902783 :: t157
private theorem h158 : Tail s99 s158 t158 :=
  Tail.step (k := 7) (j := 0) (U := {1077538303}) h157 p137924902783 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s159 := next s158 261992970493 1 0 ({130996485247} : Finset Nat)
private def t159 := 261992970493 :: t158
private theorem h159 : Tail s99 s159 t159 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h158 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s160 := next s159 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t160 := 1053651394687 :: t159
private theorem h160 : Tail s99 s160 t160 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h159 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s161 := next s160 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t161 := 1099376361463 :: t160
private theorem h161 : Tail s99 s161 t161 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h160 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s162 := next s161 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t162 := 8795010891703 :: t161
private theorem h162 : Tail s99 s162 t162 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h161 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s163 := next s136 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t163 := 1053651394687 :: t136
private theorem h163 : Tail s99 s163 t163 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h136 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s164 := next s163 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t164 := 1099376361463 :: t163
private theorem h164 : Tail s99 s164 t164 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h163 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s165 := next s164 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t165 := 4191887527903 :: t164
private theorem h165 : Tail s99 s165 t165 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h164 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s166 := next s165 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t166 := 8795010891703 :: t165
private theorem h166 : Tail s99 s166 t166 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h165 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s167 := next s158 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t167 := 1053651394687 :: t158
private theorem h167 : Tail s99 s167 t167 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h158 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s168 := next s167 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t168 := 1099376361463 :: t167
private theorem h168 : Tail s99 s168 t168 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h167 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s169 := next s168 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t169 := 4191887527903 :: t168
private theorem h169 : Tail s99 s169 t169 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h168 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s170 := next s169 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t170 := 8795010891703 :: t169
private theorem h170 : Tail s99 s170 t170 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h169 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s171 := next s117 67346143 5 0 ({2104567} : Finset Nat)
private def t171 := 67346143 :: t117
private theorem h171 : Tail s99 s171 t171 :=
  Tail.step (k := 5) (j := 0) (U := {2104567}) h117 p67346143 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s172 := next s171 196870111 5 0 ({6152191} : Finset Nat)
private def t172 := 196870111 :: t171
private theorem h172 : Tail s99 s172 t172 :=
  Tail.step (k := 5) (j := 0) (U := {6152191}) h171 p196870111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s173 := next s172 255852511 5 0 ({7995391} : Finset Nat)
private def t173 := 255852511 :: t172
private theorem h173 : Tail s99 s173 t173 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h172 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s174 := next s173 257239111 3 0 ({13,2473453} : Finset Nat)
private def t174 := 257239111 :: t173
private theorem h174 : Tail s99 s174 t174 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h173 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s175 := next s174 511705021 1 0 ({255852511} : Finset Nat)
private def t175 := 511705021 :: t174
private theorem h175 : Tail s99 s175 t175 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h174 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s176 := next s175 514478221 1 0 ({257239111} : Finset Nat)
private def t176 := 514478221 :: t175
private theorem h176 : Tail s99 s176 t176 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h175 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s177 := next s176 1023410041 1 0 ({511705021} : Finset Nat)
private def t177 := 1023410041 :: t176
private theorem h177 : Tail s99 s177 t177 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h176 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s178 := next s177 1028956441 1 0 ({514478221} : Finset Nat)
private def t178 := 1028956441 :: t177
private theorem h178 : Tail s99 s178 t178 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h177 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s179 := next s178 1073733343 5 0 ({33554167} : Finset Nat)
private def t179 := 1073733343 :: t178
private theorem h179 : Tail s99 s179 t179 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h178 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s180 := next s179 2057912881 1 0 ({1028956441} : Finset Nat)
private def t180 := 2057912881 :: t179
private theorem h180 : Tail s99 s180 t180 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h179 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s181 := next s180 2147477503 11 0 ({1048573} : Finset Nat)
private def t181 := 2147477503 :: t180
private theorem h181 : Tail s99 s181 t181 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h180 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s182 := next s181 2147483647 31 0 (∅ : Finset Nat)
private def t182 := 2147483647 :: t181
private theorem h182 : Tail s99 s182 t182 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h181 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s183 := next s182 4115825761 1 0 ({2057912881} : Finset Nat)
private def t183 := 4115825761 :: t182
private theorem h183 : Tail s99 s183 t183 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h182 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s184 := next s183 4261412863 25 0 ({127} : Finset Nat)
private def t184 := 4261412863 :: t183
private theorem h184 : Tail s99 s184 t184 :=
  Tail.step (k := 25) (j := 0) (U := {127}) h183 p4261412863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s185 := next s184 8231651521 1 0 ({4115825761} : Finset Nat)
private def t185 := 8231651521 :: t184
private theorem h185 : Tail s99 s185 t185 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h184 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s186 := next s185 100797496831 9 0 ({196870111} : Finset Nat)
private def t186 := 100797496831 :: t185
private theorem h186 : Tail s99 s186 t186 :=
  Tail.step (k := 9) (j := 0) (U := {196870111}) h185 p100797496831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s187 := next s186 130996485247 7 0 ({1023410041} : Finset Nat)
private def t187 := 130996485247 :: t186
private theorem h187 : Tail s99 s187 t187 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h186 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s188 := next s187 137422045183 17 0 ({1048447} : Finset Nat)
private def t188 := 137422045183 :: t187
private theorem h188 : Tail s99 s188 t188 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h187 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s189 := next s188 137924900863 11 0 ({67346143} : Finset Nat)
private def t189 := 137924900863 :: t188
private theorem h189 : Tail s99 s189 t189 :=
  Tail.step (k := 11) (j := 0) (U := {67346143}) h188 p137924900863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s190 := next s189 261992970493 1 0 ({130996485247} : Finset Nat)
private def t190 := 261992970493 :: t189
private theorem h190 : Tail s99 s190 t190 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h189 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s191 := next s190 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t191 := 1053651394687 :: t190
private theorem h191 : Tail s99 s191 t191 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h190 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s192 := next s191 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t192 := 1099376361463 :: t191
private theorem h192 : Tail s99 s192 t192 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h191 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s193 := next s192 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t193 := 8795010891703 :: t192
private theorem h193 : Tail s99 s193 t193 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h192 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s194 := next s117 196870111 5 0 ({6152191} : Finset Nat)
private def t194 := 196870111 :: t117
private theorem h194 : Tail s99 s194 t194 :=
  Tail.step (k := 5) (j := 0) (U := {6152191}) h117 p196870111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s195 := next s194 255852511 5 0 ({7995391} : Finset Nat)
private def t195 := 255852511 :: t194
private theorem h195 : Tail s99 s195 t195 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h194 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s196 := next s195 257239111 3 0 ({13,2473453} : Finset Nat)
private def t196 := 257239111 :: t195
private theorem h196 : Tail s99 s196 t196 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h195 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s197 := next s196 511705021 1 0 ({255852511} : Finset Nat)
private def t197 := 511705021 :: t196
private theorem h197 : Tail s99 s197 t197 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h196 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s198 := next s197 514478221 1 0 ({257239111} : Finset Nat)
private def t198 := 514478221 :: t197
private theorem h198 : Tail s99 s198 t198 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h197 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s199 := next s198 1023410041 1 0 ({511705021} : Finset Nat)
private def t199 := 1023410041 :: t198
private theorem h199 : Tail s99 s199 t199 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h198 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s200 := next s199 1028956441 1 0 ({514478221} : Finset Nat)
private def t200 := 1028956441 :: t199
private theorem h200 : Tail s99 s200 t200 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h199 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s201 := next s200 1073733343 5 0 ({33554167} : Finset Nat)
private def t201 := 1073733343 :: t200
private theorem h201 : Tail s99 s201 t201 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h200 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s202 := next s201 1077538303 9 0 ({2104567} : Finset Nat)
private def t202 := 1077538303 :: t201
private theorem h202 : Tail s99 s202 t202 :=
  Tail.step (k := 9) (j := 0) (U := {2104567}) h201 p1077538303 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s203 := next s202 2057912881 1 0 ({1028956441} : Finset Nat)
private def t203 := 2057912881 :: t202
private theorem h203 : Tail s99 s203 t203 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h202 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s204 := next s203 2147477503 11 0 ({1048573} : Finset Nat)
private def t204 := 2147477503 :: t203
private theorem h204 : Tail s99 s204 t204 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h203 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s205 := next s204 2147483647 31 0 (∅ : Finset Nat)
private def t205 := 2147483647 :: t204
private theorem h205 : Tail s99 s205 t205 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h204 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s206 := next s205 4115825761 1 0 ({2057912881} : Finset Nat)
private def t206 := 4115825761 :: t205
private theorem h206 : Tail s99 s206 t206 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h205 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s207 := next s206 4261412863 25 0 ({127} : Finset Nat)
private def t207 := 4261412863 :: t206
private theorem h207 : Tail s99 s207 t207 :=
  Tail.step (k := 25) (j := 0) (U := {127}) h206 p4261412863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s208 := next s207 8231651521 1 0 ({4115825761} : Finset Nat)
private def t208 := 8231651521 :: t207
private theorem h208 : Tail s99 s208 t208 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h207 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s209 := next s208 100797496831 9 0 ({196870111} : Finset Nat)
private def t209 := 100797496831 :: t208
private theorem h209 : Tail s99 s209 t209 :=
  Tail.step (k := 9) (j := 0) (U := {196870111}) h208 p100797496831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s210 := next s209 130996485247 7 0 ({1023410041} : Finset Nat)
private def t210 := 130996485247 :: t209
private theorem h210 : Tail s99 s210 t210 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h209 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s211 := next s210 137422045183 17 0 ({1048447} : Finset Nat)
private def t211 := 137422045183 :: t210
private theorem h211 : Tail s99 s211 t211 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h210 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s212 := next s211 137924902783 7 0 ({1077538303} : Finset Nat)
private def t212 := 137924902783 :: t211
private theorem h212 : Tail s99 s212 t212 :=
  Tail.step (k := 7) (j := 0) (U := {1077538303}) h211 p137924902783 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s213 := next s212 261992970493 1 0 ({130996485247} : Finset Nat)
private def t213 := 261992970493 :: t212
private theorem h213 : Tail s99 s213 t213 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h212 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s214 := next s213 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t214 := 1053651394687 :: t213
private theorem h214 : Tail s99 s214 t214 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h213 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s215 := next s214 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t215 := 1099376361463 :: t214
private theorem h215 : Tail s99 s215 t215 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h214 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s216 := next s215 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t216 := 8795010891703 :: t215
private theorem h216 : Tail s99 s216 t216 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h215 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s217 := next s189 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t217 := 1053651394687 :: t189
private theorem h217 : Tail s99 s217 t217 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h189 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s218 := next s217 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t218 := 1099376361463 :: t217
private theorem h218 : Tail s99 s218 t218 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h217 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s219 := next s218 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t219 := 4191887527903 :: t218
private theorem h219 : Tail s99 s219 t219 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h218 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s220 := next s219 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t220 := 8795010891703 :: t219
private theorem h220 : Tail s99 s220 t220 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h219 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s221 := next s212 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t221 := 1053651394687 :: t212
private theorem h221 : Tail s99 s221 t221 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h212 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s222 := next s221 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t222 := 1099376361463 :: t221
private theorem h222 : Tail s99 s222 t222 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h221 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s223 := next s222 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t223 := 4191887527903 :: t222
private theorem h223 : Tail s99 s223 t223 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h222 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s224 := next s223 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t224 := 8795010891703 :: t223
private theorem h224 : Tail s99 s224 t224 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h223 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s225 := next s185 130996485247 7 0 ({1023410041} : Finset Nat)
private def t225 := 130996485247 :: t185
private theorem h225 : Tail s99 s225 t225 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h185 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s226 := next s225 137422045183 17 0 ({1048447} : Finset Nat)
private def t226 := 137422045183 :: t225
private theorem h226 : Tail s99 s226 t226 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h225 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s227 := next s226 137924900863 11 0 ({67346143} : Finset Nat)
private def t227 := 137924900863 :: t226
private theorem h227 : Tail s99 s227 t227 :=
  Tail.step (k := 11) (j := 0) (U := {67346143}) h226 p137924900863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s228 := next s227 261992970493 1 0 ({130996485247} : Finset Nat)
private def t228 := 261992970493 :: t227
private theorem h228 : Tail s99 s228 t228 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h227 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s229 := next s228 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t229 := 1053651394687 :: t228
private theorem h229 : Tail s99 s229 t229 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h228 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s230 := next s229 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t230 := 1099376361463 :: t229
private theorem h230 : Tail s99 s230 t230 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h229 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s231 := next s230 6451039797247 15 0 ({196870111} : Finset Nat)
private def t231 := 6451039797247 :: t230
private theorem h231 : Tail s99 s231 t231 :=
  Tail.step (k := 15) (j := 0) (U := {196870111}) h230 p6451039797247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s232 := next s231 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t232 := 8795010891703 :: t231
private theorem h232 : Tail s99 s232 t232 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h231 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s233 := next s208 130996485247 7 0 ({1023410041} : Finset Nat)
private def t233 := 130996485247 :: t208
private theorem h233 : Tail s99 s233 t233 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h208 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s234 := next s233 137422045183 17 0 ({1048447} : Finset Nat)
private def t234 := 137422045183 :: t233
private theorem h234 : Tail s99 s234 t234 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h233 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s235 := next s234 137924902783 7 0 ({1077538303} : Finset Nat)
private def t235 := 137924902783 :: t234
private theorem h235 : Tail s99 s235 t235 :=
  Tail.step (k := 7) (j := 0) (U := {1077538303}) h234 p137924902783 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s236 := next s235 261992970493 1 0 ({130996485247} : Finset Nat)
private def t236 := 261992970493 :: t235
private theorem h236 : Tail s99 s236 t236 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h235 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s237 := next s236 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t237 := 1053651394687 :: t236
private theorem h237 : Tail s99 s237 t237 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h236 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s238 := next s237 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t238 := 1099376361463 :: t237
private theorem h238 : Tail s99 s238 t238 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h237 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s239 := next s238 6451039797247 15 0 ({196870111} : Finset Nat)
private def t239 := 6451039797247 :: t238
private theorem h239 : Tail s99 s239 t239 :=
  Tail.step (k := 15) (j := 0) (U := {196870111}) h238 p6451039797247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s240 := next s239 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t240 := 8795010891703 :: t239
private theorem h240 : Tail s99 s240 t240 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h239 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s241 := next s227 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t241 := 1053651394687 :: t227
private theorem h241 : Tail s99 s241 t241 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h227 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s242 := next s241 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t242 := 1099376361463 :: t241
private theorem h242 : Tail s99 s242 t242 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h241 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s243 := next s242 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t243 := 4191887527903 :: t242
private theorem h243 : Tail s99 s243 t243 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h242 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s244 := next s243 6451039797247 15 0 ({196870111} : Finset Nat)
private def t244 := 6451039797247 :: t243
private theorem h244 : Tail s99 s244 t244 :=
  Tail.step (k := 15) (j := 0) (U := {196870111}) h243 p6451039797247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s245 := next s244 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t245 := 8795010891703 :: t244
private theorem h245 : Tail s99 s245 t245 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h244 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s246 := next s235 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t246 := 1053651394687 :: t235
private theorem h246 : Tail s99 s246 t246 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h235 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s247 := next s246 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t247 := 1099376361463 :: t246
private theorem h247 : Tail s99 s247 t247 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h246 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s248 := next s247 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t248 := 4191887527903 :: t247
private theorem h248 : Tail s99 s248 t248 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h247 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s249 := next s248 6451039797247 15 0 ({196870111} : Finset Nat)
private def t249 := 6451039797247 :: t248
private theorem h249 : Tail s99 s249 t249 :=
  Tail.step (k := 15) (j := 0) (U := {196870111}) h248 p6451039797247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s250 := next s249 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t250 := 8795010891703 :: t249
private theorem h250 : Tail s99 s250 t250 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h249 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s251 := next s99 4111 4 0 ({257} : Finset Nat)
private def t251 := 4111 :: t99
private theorem h251 : Tail s99 s251 t251 :=
  Tail.step (k := 4) (j := 0) (U := {257}) h99 p4111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s252 := next s251 4831 5 0 ({151} : Finset Nat)
private def t252 := 4831 :: t251
private theorem h252 : Tail s99 s252 t252 :=
  Tail.step (k := 5) (j := 0) (U := {151}) h251 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s253 := next s252 8191 13 0 (∅ : Finset Nat)
private def t253 := 8191 :: t252
private theorem h253 : Tail s99 s253 t253 :=
  Tail.step (k := 13) (j := 0) (U := ∅) h252 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s254 := next s253 8221 1 0 ({4111} : Finset Nat)
private def t254 := 8221 :: t253
private theorem h254 : Tail s99 s254 t254 :=
  Tail.step (k := 1) (j := 0) (U := {4111}) h253 p8221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s255 := next s254 131071 17 0 (∅ : Finset Nat)
private def t255 := 131071 :: t254
private theorem h255 : Tail s99 s255 t255 :=
  Tail.step (k := 17) (j := 0) (U := ∅) h254 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s256 := next s255 154591 5 0 ({4831} : Finset Nat)
private def t256 := 154591 :: t255
private theorem h256 : Tail s99 s256 t256 :=
  Tail.step (k := 5) (j := 0) (U := {4831}) h255 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s257 := next s256 263071 5 0 ({8221} : Finset Nat)
private def t257 := 263071 :: t256
private theorem h257 : Tail s99 s257 t257 :=
  Tail.step (k := 5) (j := 0) (U := {8221}) h256 p263071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s258 := next s257 524287 19 0 (∅ : Finset Nat)
private def t258 := 524287 :: t257
private theorem h258 : Tail s99 s258 t258 :=
  Tail.step (k := 19) (j := 0) (U := ∅) h257 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s259 := next s258 770047 14 0 ({47} : Finset Nat)
private def t259 := 770047 :: t258
private theorem h259 : Tail s99 s259 t259 :=
  Tail.step (k := 14) (j := 0) (U := {47}) h258 p770047 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s260 := next s259 1048447 7 0 ({8191} : Finset Nat)
private def t260 := 1048447 :: t259
private theorem h260 : Tail s99 s260 t260 :=
  Tail.step (k := 7) (j := 0) (U := {8191}) h259 p1048447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s261 := next s260 1048573 1 0 ({524287} : Finset Nat)
private def t261 := 1048573 :: t260
private theorem h261 : Tail s99 s261 t261 :=
  Tail.step (k := 1) (j := 0) (U := {524287}) h260 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s262 := next s261 1236727 3 0 ({154591} : Finset Nat)
private def t262 := 1236727 :: t261
private theorem h262 : Tail s99 s262 t262 :=
  Tail.step (k := 3) (j := 0) (U := {154591}) h261 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s263 := next s262 2104567 3 0 ({263071} : Finset Nat)
private def t263 := 2104567 :: t262
private theorem h263 : Tail s99 s263 t263 :=
  Tail.step (k := 3) (j := 0) (U := {263071}) h262 p2104567 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s264 := next s263 2473453 1 0 ({1236727} : Finset Nat)
private def t264 := 2473453 :: t263
private theorem h264 : Tail s99 s264 t264 :=
  Tail.step (k := 1) (j := 0) (U := {1236727}) h263 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s265 := next s264 4194271 5 0 ({131071} : Finset Nat)
private def t265 := 4194271 :: t264
private theorem h265 : Tail s99 s265 t265 :=
  Tail.step (k := 5) (j := 0) (U := {131071}) h264 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s266 := next s265 7995391 17 0 ({61} : Finset Nat)
private def t266 := 7995391 :: t265
private theorem h266 : Tail s99 s266 t266 :=
  Tail.step (k := 17) (j := 0) (U := {61}) h265 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s267 := next s266 33554167 3 0 ({4194271} : Finset Nat)
private def t267 := 33554167 :: t266
private theorem h267 : Tail s99 s267 t267 :=
  Tail.step (k := 3) (j := 0) (U := {4194271}) h266 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s268 := next s267 67346143 5 0 ({2104567} : Finset Nat)
private def t268 := 67346143 :: t267
private theorem h268 : Tail s99 s268 t268 :=
  Tail.step (k := 5) (j := 0) (U := {2104567}) h267 p67346143 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s269 := next s268 255852511 5 0 ({7995391} : Finset Nat)
private def t269 := 255852511 :: t268
private theorem h269 : Tail s99 s269 t269 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h268 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s270 := next s269 257239111 3 0 ({13,2473453} : Finset Nat)
private def t270 := 257239111 :: t269
private theorem h270 : Tail s99 s270 t270 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h269 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s271 := next s270 511705021 1 0 ({255852511} : Finset Nat)
private def t271 := 511705021 :: t270
private theorem h271 : Tail s99 s271 t271 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h270 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s272 := next s271 514478221 1 0 ({257239111} : Finset Nat)
private def t272 := 514478221 :: t271
private theorem h272 : Tail s99 s272 t272 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h271 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s273 := next s272 1023410041 1 0 ({511705021} : Finset Nat)
private def t273 := 1023410041 :: t272
private theorem h273 : Tail s99 s273 t273 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h272 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s274 := next s273 1028956441 1 0 ({514478221} : Finset Nat)
private def t274 := 1028956441 :: t273
private theorem h274 : Tail s99 s274 t274 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h273 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s275 := next s274 1073733343 5 0 ({33554167} : Finset Nat)
private def t275 := 1073733343 :: t274
private theorem h275 : Tail s99 s275 t275 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h274 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s276 := next s275 2057912881 1 0 ({1028956441} : Finset Nat)
private def t276 := 2057912881 :: t275
private theorem h276 : Tail s99 s276 t276 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h275 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s277 := next s276 2147477503 11 0 ({1048573} : Finset Nat)
private def t277 := 2147477503 :: t276
private theorem h277 : Tail s99 s277 t277 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h276 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s278 := next s277 2147483647 31 0 (∅ : Finset Nat)
private def t278 := 2147483647 :: t277
private theorem h278 : Tail s99 s278 t278 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h277 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s279 := next s278 4115825761 1 0 ({2057912881} : Finset Nat)
private def t279 := 4115825761 :: t278
private theorem h279 : Tail s99 s279 t279 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h278 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s280 := next s279 4261412863 25 0 ({127} : Finset Nat)
private def t280 := 4261412863 :: t279
private theorem h280 : Tail s99 s280 t280 :=
  Tail.step (k := 25) (j := 0) (U := {127}) h279 p4261412863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s281 := next s280 8231651521 1 0 ({4115825761} : Finset Nat)
private def t281 := 8231651521 :: t280
private theorem h281 : Tail s99 s281 t281 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h280 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s282 := next s281 100931600383 17 0 ({770047} : Finset Nat)
private def t282 := 100931600383 :: t281
private theorem h282 : Tail s99 s282 t282 :=
  Tail.step (k := 17) (j := 0) (U := {770047}) h281 p100931600383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s283 := next s282 130996485247 7 0 ({1023410041} : Finset Nat)
private def t283 := 130996485247 :: t282
private theorem h283 : Tail s99 s283 t283 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h282 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s284 := next s283 137422045183 17 0 ({1048447} : Finset Nat)
private def t284 := 137422045183 :: t283
private theorem h284 : Tail s99 s284 t284 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h283 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s285 := next s284 137924900863 11 0 ({67346143} : Finset Nat)
private def t285 := 137924900863 :: t284
private theorem h285 : Tail s99 s285 t285 :=
  Tail.step (k := 11) (j := 0) (U := {67346143}) h284 p137924900863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s286 := next s285 261992970493 1 0 ({130996485247} : Finset Nat)
private def t286 := 261992970493 :: t285
private theorem h286 : Tail s99 s286 t286 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h285 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s287 := next s286 807452803063 3 0 ({100931600383} : Finset Nat)
private def t287 := 807452803063 :: t286
private theorem h287 : Tail s99 s287 t287 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h286 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s288 := next s287 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t288 := 1053651394687 :: t287
private theorem h288 : Tail s99 s288 t288 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h287 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s289 := next s288 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t289 := 1099376361463 :: t288
private theorem h289 : Tail s99 s289 t289 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h288 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s290 := next s289 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t290 := 6459622424503 :: t289
private theorem h290 : Tail s99 s290 t290 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h289 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s291 := next s290 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t291 := 8795010891703 :: t290
private theorem h291 : Tail s99 s291 t291 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h290 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s292 := next s267 255852511 5 0 ({7995391} : Finset Nat)
private def t292 := 255852511 :: t267
private theorem h292 : Tail s99 s292 t292 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h267 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s293 := next s292 257239111 3 0 ({13,2473453} : Finset Nat)
private def t293 := 257239111 :: t292
private theorem h293 : Tail s99 s293 t293 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h292 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s294 := next s293 511705021 1 0 ({255852511} : Finset Nat)
private def t294 := 511705021 :: t293
private theorem h294 : Tail s99 s294 t294 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h293 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s295 := next s294 514478221 1 0 ({257239111} : Finset Nat)
private def t295 := 514478221 :: t294
private theorem h295 : Tail s99 s295 t295 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h294 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s296 := next s295 1023410041 1 0 ({511705021} : Finset Nat)
private def t296 := 1023410041 :: t295
private theorem h296 : Tail s99 s296 t296 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h295 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s297 := next s296 1028956441 1 0 ({514478221} : Finset Nat)
private def t297 := 1028956441 :: t296
private theorem h297 : Tail s99 s297 t297 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h296 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s298 := next s297 1073733343 5 0 ({33554167} : Finset Nat)
private def t298 := 1073733343 :: t297
private theorem h298 : Tail s99 s298 t298 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h297 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s299 := next s298 1077538303 9 0 ({2104567} : Finset Nat)
private def t299 := 1077538303 :: t298
private theorem h299 : Tail s99 s299 t299 :=
  Tail.step (k := 9) (j := 0) (U := {2104567}) h298 p1077538303 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s300 := next s299 2057912881 1 0 ({1028956441} : Finset Nat)
private def t300 := 2057912881 :: t299
private theorem h300 : Tail s99 s300 t300 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h299 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s301 := next s300 2147477503 11 0 ({1048573} : Finset Nat)
private def t301 := 2147477503 :: t300
private theorem h301 : Tail s99 s301 t301 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h300 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s302 := next s301 2147483647 31 0 (∅ : Finset Nat)
private def t302 := 2147483647 :: t301
private theorem h302 : Tail s99 s302 t302 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h301 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s303 := next s302 4115825761 1 0 ({2057912881} : Finset Nat)
private def t303 := 4115825761 :: t302
private theorem h303 : Tail s99 s303 t303 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h302 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s304 := next s303 4261412863 25 0 ({127} : Finset Nat)
private def t304 := 4261412863 :: t303
private theorem h304 : Tail s99 s304 t304 :=
  Tail.step (k := 25) (j := 0) (U := {127}) h303 p4261412863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s305 := next s304 8231651521 1 0 ({4115825761} : Finset Nat)
private def t305 := 8231651521 :: t304
private theorem h305 : Tail s99 s305 t305 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h304 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s306 := next s305 100931600383 17 0 ({770047} : Finset Nat)
private def t306 := 100931600383 :: t305
private theorem h306 : Tail s99 s306 t306 :=
  Tail.step (k := 17) (j := 0) (U := {770047}) h305 p100931600383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s307 := next s306 130996485247 7 0 ({1023410041} : Finset Nat)
private def t307 := 130996485247 :: t306
private theorem h307 : Tail s99 s307 t307 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h306 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s308 := next s307 137422045183 17 0 ({1048447} : Finset Nat)
private def t308 := 137422045183 :: t307
private theorem h308 : Tail s99 s308 t308 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h307 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s309 := next s308 137924902783 7 0 ({1077538303} : Finset Nat)
private def t309 := 137924902783 :: t308
private theorem h309 : Tail s99 s309 t309 :=
  Tail.step (k := 7) (j := 0) (U := {1077538303}) h308 p137924902783 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s310 := next s309 261992970493 1 0 ({130996485247} : Finset Nat)
private def t310 := 261992970493 :: t309
private theorem h310 : Tail s99 s310 t310 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h309 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s311 := next s310 807452803063 3 0 ({100931600383} : Finset Nat)
private def t311 := 807452803063 :: t310
private theorem h311 : Tail s99 s311 t311 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h310 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s312 := next s311 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t312 := 1053651394687 :: t311
private theorem h312 : Tail s99 s312 t312 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h311 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s313 := next s312 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t313 := 1099376361463 :: t312
private theorem h313 : Tail s99 s313 t313 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h312 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s314 := next s313 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t314 := 6459622424503 :: t313
private theorem h314 : Tail s99 s314 t314 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h313 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s315 := next s314 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t315 := 8795010891703 :: t314
private theorem h315 : Tail s99 s315 t315 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h314 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s316 := next s285 807452803063 3 0 ({100931600383} : Finset Nat)
private def t316 := 807452803063 :: t285
private theorem h316 : Tail s99 s316 t316 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h285 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s317 := next s316 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t317 := 1053651394687 :: t316
private theorem h317 : Tail s99 s317 t317 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h316 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s318 := next s317 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t318 := 1099376361463 :: t317
private theorem h318 : Tail s99 s318 t318 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h317 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s319 := next s318 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t319 := 4191887527903 :: t318
private theorem h319 : Tail s99 s319 t319 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h318 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s320 := next s319 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t320 := 6459622424503 :: t319
private theorem h320 : Tail s99 s320 t320 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h319 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s321 := next s320 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t321 := 8795010891703 :: t320
private theorem h321 : Tail s99 s321 t321 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h320 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s322 := next s309 807452803063 3 0 ({100931600383} : Finset Nat)
private def t322 := 807452803063 :: t309
private theorem h322 : Tail s99 s322 t322 :=
  Tail.step (k := 3) (j := 0) (U := {100931600383}) h309 p807452803063 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s323 := next s322 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t323 := 1053651394687 :: t322
private theorem h323 : Tail s99 s323 t323 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h322 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s324 := next s323 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t324 := 1099376361463 :: t323
private theorem h324 : Tail s99 s324 t324 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h323 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s325 := next s324 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t325 := 4191887527903 :: t324
private theorem h325 : Tail s99 s325 t325 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h324 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s326 := next s325 6459622424503 3 0 ({807452803063} : Finset Nat)
private def t326 := 6459622424503 :: t325
private theorem h326 : Tail s99 s326 t326 :=
  Tail.step (k := 3) (j := 0) (U := {807452803063}) h325 p6459622424503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s327 := next s326 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t327 := 8795010891703 :: t326
private theorem h327 : Tail s99 s327 t327 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h326 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s328 := next s119 255852511 5 0 ({7995391} : Finset Nat)
private def t328 := 255852511 :: t119
private theorem h328 : Tail s99 s328 t328 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h119 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s329 := next s328 257239111 3 0 ({13,2473453} : Finset Nat)
private def t329 := 257239111 :: t328
private theorem h329 : Tail s99 s329 t329 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h328 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s330 := next s329 511705021 1 0 ({255852511} : Finset Nat)
private def t330 := 511705021 :: t329
private theorem h330 : Tail s99 s330 t330 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h329 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s331 := next s330 514478221 1 0 ({257239111} : Finset Nat)
private def t331 := 514478221 :: t330
private theorem h331 : Tail s99 s331 t331 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h330 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s332 := next s331 1023410041 1 0 ({511705021} : Finset Nat)
private def t332 := 1023410041 :: t331
private theorem h332 : Tail s99 s332 t332 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h331 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s333 := next s332 1028956441 1 0 ({514478221} : Finset Nat)
private def t333 := 1028956441 :: t332
private theorem h333 : Tail s99 s333 t333 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h332 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s334 := next s333 1073733343 5 0 ({33554167} : Finset Nat)
private def t334 := 1073733343 :: t333
private theorem h334 : Tail s99 s334 t334 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h333 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s335 := next s334 2057912881 1 0 ({1028956441} : Finset Nat)
private def t335 := 2057912881 :: t334
private theorem h335 : Tail s99 s335 t335 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h334 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s336 := next s335 2147477503 11 0 ({1048573} : Finset Nat)
private def t336 := 2147477503 :: t335
private theorem h336 : Tail s99 s336 t336 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h335 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s337 := next s336 2147483647 31 0 (∅ : Finset Nat)
private def t337 := 2147483647 :: t336
private theorem h337 : Tail s99 s337 t337 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h336 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s338 := next s337 4115825761 1 0 ({2057912881} : Finset Nat)
private def t338 := 4115825761 :: t337
private theorem h338 : Tail s99 s338 t338 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h337 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s339 := next s338 8231651521 1 0 ({4115825761} : Finset Nat)
private def t339 := 8231651521 :: t338
private theorem h339 : Tail s99 s339 t339 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h338 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s340 := next s339 12501251857 1 0 ({127,49217527} : Finset Nat)
private def t340 := 12501251857 :: t339
private theorem h340 : Tail s99 s340 t340 :=
  Tail.step (k := 1) (j := 0) (U := {127,49217527}) h339 p12501251857 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s341 := next s340 130996485247 7 0 ({1023410041} : Finset Nat)
private def t341 := 130996485247 :: t340
private theorem h341 : Tail s99 s341 t341 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h340 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s342 := next s341 137422045183 17 0 ({1048447} : Finset Nat)
private def t342 := 137422045183 :: t341
private theorem h342 : Tail s99 s342 t342 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h341 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s343 := next s342 137924900863 11 0 ({67346143} : Finset Nat)
private def t343 := 137924900863 :: t342
private theorem h343 : Tail s99 s343 t343 :=
  Tail.step (k := 11) (j := 0) (U := {67346143}) h342 p137924900863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s344 := next s343 261992970493 1 0 ({130996485247} : Finset Nat)
private def t344 := 261992970493 :: t343
private theorem h344 : Tail s99 s344 t344 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h343 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s345 := next s344 400040059423 5 0 ({12501251857} : Finset Nat)
private def t345 := 400040059423 :: t344
private theorem h345 : Tail s99 s345 t345 :=
  Tail.step (k := 5) (j := 0) (U := {12501251857}) h344 p400040059423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s346 := next s345 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t346 := 1053651394687 :: t345
private theorem h346 : Tail s99 s346 t346 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h345 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s347 := next s346 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t347 := 1099376361463 :: t346
private theorem h347 : Tail s99 s347 t347 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h346 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s348 := next s347 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t348 := 8795010891703 :: t347
private theorem h348 : Tail s99 s348 t348 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h347 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s349 := next s118 255852511 5 0 ({7995391} : Finset Nat)
private def t349 := 255852511 :: t118
private theorem h349 : Tail s99 s349 t349 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h118 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s350 := next s349 257239111 3 0 ({13,2473453} : Finset Nat)
private def t350 := 257239111 :: t349
private theorem h350 : Tail s99 s350 t350 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h349 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s351 := next s350 511705021 1 0 ({255852511} : Finset Nat)
private def t351 := 511705021 :: t350
private theorem h351 : Tail s99 s351 t351 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h350 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s352 := next s351 514478221 1 0 ({257239111} : Finset Nat)
private def t352 := 514478221 :: t351
private theorem h352 : Tail s99 s352 t352 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h351 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s353 := next s352 1023410041 1 0 ({511705021} : Finset Nat)
private def t353 := 1023410041 :: t352
private theorem h353 : Tail s99 s353 t353 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h352 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s354 := next s353 1028956441 1 0 ({514478221} : Finset Nat)
private def t354 := 1028956441 :: t353
private theorem h354 : Tail s99 s354 t354 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h353 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s355 := next s354 1073733343 5 0 ({33554167} : Finset Nat)
private def t355 := 1073733343 :: t354
private theorem h355 : Tail s99 s355 t355 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h354 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s356 := next s355 1077538303 9 0 ({2104567} : Finset Nat)
private def t356 := 1077538303 :: t355
private theorem h356 : Tail s99 s356 t356 :=
  Tail.step (k := 9) (j := 0) (U := {2104567}) h355 p1077538303 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s357 := next s356 2057912881 1 0 ({1028956441} : Finset Nat)
private def t357 := 2057912881 :: t356
private theorem h357 : Tail s99 s357 t357 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h356 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s358 := next s357 2147477503 11 0 ({1048573} : Finset Nat)
private def t358 := 2147477503 :: t357
private theorem h358 : Tail s99 s358 t358 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h357 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s359 := next s358 2147483647 31 0 (∅ : Finset Nat)
private def t359 := 2147483647 :: t358
private theorem h359 : Tail s99 s359 t359 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h358 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s360 := next s359 4115825761 1 0 ({2057912881} : Finset Nat)
private def t360 := 4115825761 :: t359
private theorem h360 : Tail s99 s360 t360 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h359 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s361 := next s360 8231651521 1 0 ({4115825761} : Finset Nat)
private def t361 := 8231651521 :: t360
private theorem h361 : Tail s99 s361 t361 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h360 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s362 := next s361 12501251857 1 0 ({127,49217527} : Finset Nat)
private def t362 := 12501251857 :: t361
private theorem h362 : Tail s99 s362 t362 :=
  Tail.step (k := 1) (j := 0) (U := {127,49217527}) h361 p12501251857 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s363 := next s362 130996485247 7 0 ({1023410041} : Finset Nat)
private def t363 := 130996485247 :: t362
private theorem h363 : Tail s99 s363 t363 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h362 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s364 := next s363 137422045183 17 0 ({1048447} : Finset Nat)
private def t364 := 137422045183 :: t363
private theorem h364 : Tail s99 s364 t364 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h363 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s365 := next s364 137924902783 7 0 ({1077538303} : Finset Nat)
private def t365 := 137924902783 :: t364
private theorem h365 : Tail s99 s365 t365 :=
  Tail.step (k := 7) (j := 0) (U := {1077538303}) h364 p137924902783 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s366 := next s365 261992970493 1 0 ({130996485247} : Finset Nat)
private def t366 := 261992970493 :: t365
private theorem h366 : Tail s99 s366 t366 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h365 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s367 := next s366 400040059423 5 0 ({12501251857} : Finset Nat)
private def t367 := 400040059423 :: t366
private theorem h367 : Tail s99 s367 t367 :=
  Tail.step (k := 5) (j := 0) (U := {12501251857}) h366 p400040059423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s368 := next s367 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t368 := 1053651394687 :: t367
private theorem h368 : Tail s99 s368 t368 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h367 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s369 := next s368 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t369 := 1099376361463 :: t368
private theorem h369 : Tail s99 s369 t369 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h368 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s370 := next s369 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t370 := 8795010891703 :: t369
private theorem h370 : Tail s99 s370 t370 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h369 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s371 := next s343 400040059423 5 0 ({12501251857} : Finset Nat)
private def t371 := 400040059423 :: t343
private theorem h371 : Tail s99 s371 t371 :=
  Tail.step (k := 5) (j := 0) (U := {12501251857}) h343 p400040059423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s372 := next s371 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t372 := 1053651394687 :: t371
private theorem h372 : Tail s99 s372 t372 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h371 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s373 := next s372 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t373 := 1099376361463 :: t372
private theorem h373 : Tail s99 s373 t373 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h372 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s374 := next s373 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t374 := 4191887527903 :: t373
private theorem h374 : Tail s99 s374 t374 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h373 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s375 := next s374 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t375 := 8795010891703 :: t374
private theorem h375 : Tail s99 s375 t375 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h374 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s376 := next s365 400040059423 5 0 ({12501251857} : Finset Nat)
private def t376 := 400040059423 :: t365
private theorem h376 : Tail s99 s376 t376 :=
  Tail.step (k := 5) (j := 0) (U := {12501251857}) h365 p400040059423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s377 := next s376 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t377 := 1053651394687 :: t376
private theorem h377 : Tail s99 s377 t377 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h376 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s378 := next s377 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t378 := 1099376361463 :: t377
private theorem h378 : Tail s99 s378 t378 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h377 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s379 := next s378 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t379 := 4191887527903 :: t378
private theorem h379 : Tail s99 s379 t379 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h378 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s380 := next s379 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t380 := 8795010891703 :: t379
private theorem h380 : Tail s99 s380 t380 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h379 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s381 := next s102 6007 3 0 ({751} : Finset Nat)
private def t381 := 6007 :: t102
private theorem h381 : Tail s99 s381 t381 :=
  Tail.step (k := 3) (j := 0) (U := {751}) h102 p6007 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s382 := next s381 8191 13 0 (∅ : Finset Nat)
private def t382 := 8191 :: t381
private theorem h382 : Tail s99 s382 t382 :=
  Tail.step (k := 13) (j := 0) (U := ∅) h381 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s383 := next s382 8221 1 0 ({4111} : Finset Nat)
private def t383 := 8221 :: t382
private theorem h383 : Tail s99 s383 t383 :=
  Tail.step (k := 1) (j := 0) (U := {4111}) h382 p8221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s384 := next s383 131071 17 0 (∅ : Finset Nat)
private def t384 := 131071 :: t383
private theorem h384 : Tail s99 s384 t384 :=
  Tail.step (k := 17) (j := 0) (U := ∅) h383 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s385 := next s384 154591 5 0 ({4831} : Finset Nat)
private def t385 := 154591 :: t384
private theorem h385 : Tail s99 s385 t385 :=
  Tail.step (k := 5) (j := 0) (U := {4831}) h384 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s386 := next s385 263071 5 0 ({8221} : Finset Nat)
private def t386 := 263071 :: t385
private theorem h386 : Tail s99 s386 t386 :=
  Tail.step (k := 5) (j := 0) (U := {8221}) h385 p263071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s387 := next s386 524287 19 0 (∅ : Finset Nat)
private def t387 := 524287 :: t386
private theorem h387 : Tail s99 s387 t387 :=
  Tail.step (k := 19) (j := 0) (U := ∅) h386 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s388 := next s387 1048447 7 0 ({8191} : Finset Nat)
private def t388 := 1048447 :: t387
private theorem h388 : Tail s99 s388 t388 :=
  Tail.step (k := 7) (j := 0) (U := {8191}) h387 p1048447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s389 := next s388 1048573 1 0 ({524287} : Finset Nat)
private def t389 := 1048573 :: t388
private theorem h389 : Tail s99 s389 t389 :=
  Tail.step (k := 1) (j := 0) (U := {524287}) h388 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s390 := next s389 1236727 3 0 ({154591} : Finset Nat)
private def t390 := 1236727 :: t389
private theorem h390 : Tail s99 s390 t390 :=
  Tail.step (k := 3) (j := 0) (U := {154591}) h389 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s391 := next s390 2104567 3 0 ({263071} : Finset Nat)
private def t391 := 2104567 :: t390
private theorem h391 : Tail s99 s391 t391 :=
  Tail.step (k := 3) (j := 0) (U := {263071}) h390 p2104567 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s392 := next s391 2473453 1 0 ({1236727} : Finset Nat)
private def t392 := 2473453 :: t391
private theorem h392 : Tail s99 s392 t392 :=
  Tail.step (k := 1) (j := 0) (U := {1236727}) h391 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s393 := next s392 4194271 5 0 ({131071} : Finset Nat)
private def t393 := 4194271 :: t392
private theorem h393 : Tail s99 s393 t393 :=
  Tail.step (k := 5) (j := 0) (U := {131071}) h392 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s394 := next s393 7995391 17 0 ({61} : Finset Nat)
private def t394 := 7995391 :: t393
private theorem h394 : Tail s99 s394 t394 :=
  Tail.step (k := 17) (j := 0) (U := {61}) h393 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s395 := next s394 24412447 5 0 ({127,6007} : Finset Nat)
private def t395 := 24412447 :: t394
private theorem h395 : Tail s99 s395 t395 :=
  Tail.step (k := 5) (j := 0) (U := {127,6007}) h394 p24412447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s396 := next s395 33554167 3 0 ({4194271} : Finset Nat)
private def t396 := 33554167 :: t395
private theorem h396 : Tail s99 s396 t396 :=
  Tail.step (k := 3) (j := 0) (U := {4194271}) h395 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s397 := next s396 67346143 5 0 ({2104567} : Finset Nat)
private def t397 := 67346143 :: t396
private theorem h397 : Tail s99 s397 t397 :=
  Tail.step (k := 5) (j := 0) (U := {2104567}) h396 p67346143 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s398 := next s397 255852511 5 0 ({7995391} : Finset Nat)
private def t398 := 255852511 :: t397
private theorem h398 : Tail s99 s398 t398 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h397 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s399 := next s398 257239111 3 0 ({13,2473453} : Finset Nat)
private def t399 := 257239111 :: t398
private theorem h399 : Tail s99 s399 t399 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h398 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s400 := next s399 511705021 1 0 ({255852511} : Finset Nat)
private def t400 := 511705021 :: t399
private theorem h400 : Tail s99 s400 t400 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h399 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s401 := next s400 514478221 1 0 ({257239111} : Finset Nat)
private def t401 := 514478221 :: t400
private theorem h401 : Tail s99 s401 t401 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h400 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s402 := next s401 1023410041 1 0 ({511705021} : Finset Nat)
private def t402 := 1023410041 :: t401
private theorem h402 : Tail s99 s402 t402 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h401 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s403 := next s402 1028956441 1 0 ({514478221} : Finset Nat)
private def t403 := 1028956441 :: t402
private theorem h403 : Tail s99 s403 t403 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h402 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s404 := next s403 1073733343 5 0 ({33554167} : Finset Nat)
private def t404 := 1073733343 :: t403
private theorem h404 : Tail s99 s404 t404 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h403 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s405 := next s404 2057912881 1 0 ({1028956441} : Finset Nat)
private def t405 := 2057912881 :: t404
private theorem h405 : Tail s99 s405 t405 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h404 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s406 := next s405 2147477503 11 0 ({1048573} : Finset Nat)
private def t406 := 2147477503 :: t405
private theorem h406 : Tail s99 s406 t406 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h405 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s407 := next s406 2147483647 31 0 (∅ : Finset Nat)
private def t407 := 2147483647 :: t406
private theorem h407 : Tail s99 s407 t407 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h406 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s408 := next s407 4115825761 1 0 ({2057912881} : Finset Nat)
private def t408 := 4115825761 :: t407
private theorem h408 : Tail s99 s408 t408 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h407 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s409 := next s408 8231651521 1 0 ({4115825761} : Finset Nat)
private def t409 := 8231651521 :: t408
private theorem h409 : Tail s99 s409 t409 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h408 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s410 := next s409 12499172863 9 0 ({24412447} : Finset Nat)
private def t410 := 12499172863 :: t409
private theorem h410 : Tail s99 s410 t410 :=
  Tail.step (k := 9) (j := 0) (U := {24412447}) h409 p12499172863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s411 := next s410 130996485247 7 0 ({1023410041} : Finset Nat)
private def t411 := 130996485247 :: t410
private theorem h411 : Tail s99 s411 t411 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h410 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s412 := next s411 137422045183 17 0 ({1048447} : Finset Nat)
private def t412 := 137422045183 :: t411
private theorem h412 : Tail s99 s412 t412 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h411 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s413 := next s412 137924900863 11 0 ({67346143} : Finset Nat)
private def t413 := 137924900863 :: t412
private theorem h413 : Tail s99 s413 t413 :=
  Tail.step (k := 11) (j := 0) (U := {67346143}) h412 p137924900863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s414 := next s413 261992970493 1 0 ({130996485247} : Finset Nat)
private def t414 := 261992970493 :: t413
private theorem h414 : Tail s99 s414 t414 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h413 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s415 := next s414 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t415 := 1053651394687 :: t414
private theorem h415 : Tail s99 s415 t415 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h414 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s416 := next s415 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t416 := 1099376361463 :: t415
private theorem h416 : Tail s99 s416 t416 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h415 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s417 := next s416 1599894126463 7 0 ({12499172863} : Finset Nat)
private def t417 := 1599894126463 :: t416
private theorem h417 : Tail s99 s417 t417 :=
  Tail.step (k := 7) (j := 0) (U := {12499172863}) h416 p1599894126463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s418 := next s417 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t418 := 8795010891703 :: t417
private theorem h418 : Tail s99 s418 t418 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h417 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s419 := next s396 255852511 5 0 ({7995391} : Finset Nat)
private def t419 := 255852511 :: t396
private theorem h419 : Tail s99 s419 t419 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h396 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s420 := next s419 257239111 3 0 ({13,2473453} : Finset Nat)
private def t420 := 257239111 :: t419
private theorem h420 : Tail s99 s420 t420 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h419 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s421 := next s420 511705021 1 0 ({255852511} : Finset Nat)
private def t421 := 511705021 :: t420
private theorem h421 : Tail s99 s421 t421 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h420 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s422 := next s421 514478221 1 0 ({257239111} : Finset Nat)
private def t422 := 514478221 :: t421
private theorem h422 : Tail s99 s422 t422 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h421 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s423 := next s422 1023410041 1 0 ({511705021} : Finset Nat)
private def t423 := 1023410041 :: t422
private theorem h423 : Tail s99 s423 t423 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h422 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s424 := next s423 1028956441 1 0 ({514478221} : Finset Nat)
private def t424 := 1028956441 :: t423
private theorem h424 : Tail s99 s424 t424 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h423 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s425 := next s424 1073733343 5 0 ({33554167} : Finset Nat)
private def t425 := 1073733343 :: t424
private theorem h425 : Tail s99 s425 t425 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h424 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s426 := next s425 1077538303 9 0 ({2104567} : Finset Nat)
private def t426 := 1077538303 :: t425
private theorem h426 : Tail s99 s426 t426 :=
  Tail.step (k := 9) (j := 0) (U := {2104567}) h425 p1077538303 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s427 := next s426 2057912881 1 0 ({1028956441} : Finset Nat)
private def t427 := 2057912881 :: t426
private theorem h427 : Tail s99 s427 t427 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h426 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s428 := next s427 2147477503 11 0 ({1048573} : Finset Nat)
private def t428 := 2147477503 :: t427
private theorem h428 : Tail s99 s428 t428 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h427 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s429 := next s428 2147483647 31 0 (∅ : Finset Nat)
private def t429 := 2147483647 :: t428
private theorem h429 : Tail s99 s429 t429 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h428 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s430 := next s429 4115825761 1 0 ({2057912881} : Finset Nat)
private def t430 := 4115825761 :: t429
private theorem h430 : Tail s99 s430 t430 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h429 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s431 := next s430 8231651521 1 0 ({4115825761} : Finset Nat)
private def t431 := 8231651521 :: t430
private theorem h431 : Tail s99 s431 t431 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h430 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s432 := next s431 12499172863 9 0 ({24412447} : Finset Nat)
private def t432 := 12499172863 :: t431
private theorem h432 : Tail s99 s432 t432 :=
  Tail.step (k := 9) (j := 0) (U := {24412447}) h431 p12499172863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s433 := next s432 130996485247 7 0 ({1023410041} : Finset Nat)
private def t433 := 130996485247 :: t432
private theorem h433 : Tail s99 s433 t433 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h432 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s434 := next s433 137422045183 17 0 ({1048447} : Finset Nat)
private def t434 := 137422045183 :: t433
private theorem h434 : Tail s99 s434 t434 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h433 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s435 := next s434 137924902783 7 0 ({1077538303} : Finset Nat)
private def t435 := 137924902783 :: t434
private theorem h435 : Tail s99 s435 t435 :=
  Tail.step (k := 7) (j := 0) (U := {1077538303}) h434 p137924902783 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s436 := next s435 261992970493 1 0 ({130996485247} : Finset Nat)
private def t436 := 261992970493 :: t435
private theorem h436 : Tail s99 s436 t436 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h435 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s437 := next s436 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t437 := 1053651394687 :: t436
private theorem h437 : Tail s99 s437 t437 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h436 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s438 := next s437 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t438 := 1099376361463 :: t437
private theorem h438 : Tail s99 s438 t438 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h437 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s439 := next s438 1599894126463 7 0 ({12499172863} : Finset Nat)
private def t439 := 1599894126463 :: t438
private theorem h439 : Tail s99 s439 t439 :=
  Tail.step (k := 7) (j := 0) (U := {12499172863}) h438 p1599894126463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s440 := next s439 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t440 := 8795010891703 :: t439
private theorem h440 : Tail s99 s440 t440 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h439 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s441 := next s413 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t441 := 1053651394687 :: t413
private theorem h441 : Tail s99 s441 t441 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h413 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s442 := next s441 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t442 := 1099376361463 :: t441
private theorem h442 : Tail s99 s442 t442 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h441 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s443 := next s442 1599894126463 7 0 ({12499172863} : Finset Nat)
private def t443 := 1599894126463 :: t442
private theorem h443 : Tail s99 s443 t443 :=
  Tail.step (k := 7) (j := 0) (U := {12499172863}) h442 p1599894126463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s444 := next s443 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t444 := 4191887527903 :: t443
private theorem h444 : Tail s99 s444 t444 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h443 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s445 := next s444 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t445 := 8795010891703 :: t444
private theorem h445 : Tail s99 s445 t445 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h444 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s446 := next s435 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t446 := 1053651394687 :: t435
private theorem h446 : Tail s99 s446 t446 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h435 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s447 := next s446 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t447 := 1099376361463 :: t446
private theorem h447 : Tail s99 s447 t447 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h446 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s448 := next s447 1599894126463 7 0 ({12499172863} : Finset Nat)
private def t448 := 1599894126463 :: t447
private theorem h448 : Tail s99 s448 t448 :=
  Tail.step (k := 7) (j := 0) (U := {12499172863}) h447 p1599894126463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s449 := next s448 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t449 := 4191887527903 :: t448
private theorem h449 : Tail s99 s449 t449 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h448 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s450 := next s449 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t450 := 8795010891703 :: t449
private theorem h450 : Tail s99 s450 t450 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h449 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s451 := next s4 281 1 1 ({47} : Finset Nat)
private def w451 := 281 :: w4
private theorem r451 : Run s451 w451 :=
  Run.step (k := 1) (j := 1) (U := {47}) r4 p281 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def base281 := s451
def prefix281 := w451
private def t451 : List Nat := []
private theorem h451 : Tail s451 s451 t451 := .nil

theorem coordinates281 : base281.remaining = 41 ∧ base281.floor = 281
    ∧ base281.threes = 0 ∧ base281.scale = 2^40
    ∧ base281.support = ({13,43,61,127,151,281} : Finset Nat) := by decide +kernel

private def s452 := next s451 1123 2 0 ({281} : Finset Nat)
private def t452 := 1123 :: t451
private theorem h452 : Tail s451 s452 t452 :=
  Tail.step (k := 2) (j := 0) (U := {281}) h451 p1123 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s453 := next s452 4831 5 0 ({151} : Finset Nat)
private def t453 := 4831 :: t452
private theorem h453 : Tail s451 s453 t453 :=
  Tail.step (k := 5) (j := 0) (U := {151}) h452 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s454 := next s453 5503 7 0 ({43} : Finset Nat)
private def t454 := 5503 :: t453
private theorem h454 : Tail s451 s454 t454 :=
  Tail.step (k := 7) (j := 0) (U := {43}) h453 p5503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s455 := next s454 8191 13 0 (∅ : Finset Nat)
private def t455 := 8191 :: t454
private theorem h455 : Tail s451 s455 t455 :=
  Tail.step (k := 13) (j := 0) (U := ∅) h454 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s456 := next s455 131071 17 0 (∅ : Finset Nat)
private def t456 := 131071 :: t455
private theorem h456 : Tail s451 s456 t456 :=
  Tail.step (k := 17) (j := 0) (U := ∅) h455 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s457 := next s456 143743 7 0 ({1123} : Finset Nat)
private def t457 := 143743 :: t456
private theorem h457 : Tail s451 s457 t457 :=
  Tail.step (k := 7) (j := 0) (U := {1123}) h456 p143743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s458 := next s457 154591 5 0 ({4831} : Finset Nat)
private def t458 := 154591 :: t457
private theorem h458 : Tail s451 s458 t458 :=
  Tail.step (k := 5) (j := 0) (U := {4831}) h457 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s459 := next s458 524287 19 0 (∅ : Finset Nat)
private def t459 := 524287 :: t458
private theorem h459 : Tail s451 s459 t459 :=
  Tail.step (k := 19) (j := 0) (U := ∅) h458 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s460 := next s459 1048447 7 0 ({8191} : Finset Nat)
private def t460 := 1048447 :: t459
private theorem h460 : Tail s451 s460 t460 :=
  Tail.step (k := 7) (j := 0) (U := {8191}) h459 p1048447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s461 := next s460 1048573 1 0 ({524287} : Finset Nat)
private def t461 := 1048573 :: t460
private theorem h461 : Tail s451 s461 t461 :=
  Tail.step (k := 1) (j := 0) (U := {524287}) h460 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s462 := next s461 1149943 3 0 ({143743} : Finset Nat)
private def t462 := 1149943 :: t461
private theorem h462 : Tail s451 s462 t462 :=
  Tail.step (k := 3) (j := 0) (U := {143743}) h461 p1149943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s463 := next s462 1236727 3 0 ({154591} : Finset Nat)
private def t463 := 1236727 :: t462
private theorem h463 : Tail s451 s463 t463 :=
  Tail.step (k := 3) (j := 0) (U := {154591}) h462 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s464 := next s463 2473453 1 0 ({1236727} : Finset Nat)
private def t464 := 2473453 :: t463
private theorem h464 : Tail s451 s464 t464 :=
  Tail.step (k := 1) (j := 0) (U := {1236727}) h463 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s465 := next s464 4194271 5 0 ({131071} : Finset Nat)
private def t465 := 4194271 :: t464
private theorem h465 : Tail s451 s465 t465 :=
  Tail.step (k := 5) (j := 0) (U := {131071}) h464 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s466 := next s465 7995391 17 0 ({61} : Finset Nat)
private def t466 := 7995391 :: t465
private theorem h466 : Tail s451 s466 t466 :=
  Tail.step (k := 17) (j := 0) (U := {61}) h465 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s467 := next s466 9199543 3 0 ({1149943} : Finset Nat)
private def t467 := 9199543 :: t466
private theorem h467 : Tail s451 s467 t467 :=
  Tail.step (k := 3) (j := 0) (U := {1149943}) h466 p9199543 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s468 := next s467 33554167 3 0 ({4194271} : Finset Nat)
private def t468 := 33554167 :: t467
private theorem h468 : Tail s451 s468 t468 :=
  Tail.step (k := 3) (j := 0) (U := {4194271}) h467 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s469 := next s468 255852511 5 0 ({7995391} : Finset Nat)
private def t469 := 255852511 :: t468
private theorem h469 : Tail s451 s469 t469 :=
  Tail.step (k := 5) (j := 0) (U := {7995391}) h468 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s470 := next s469 257239111 3 0 ({13,2473453} : Finset Nat)
private def t470 := 257239111 :: t469
private theorem h470 : Tail s451 s470 t470 :=
  Tail.step (k := 3) (j := 0) (U := {13,2473453}) h469 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s471 := next s470 511705021 1 0 ({255852511} : Finset Nat)
private def t471 := 511705021 :: t470
private theorem h471 : Tail s451 s471 t471 :=
  Tail.step (k := 1) (j := 0) (U := {255852511}) h470 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s472 := next s471 514478221 1 0 ({257239111} : Finset Nat)
private def t472 := 514478221 :: t471
private theorem h472 : Tail s451 s472 t472 :=
  Tail.step (k := 1) (j := 0) (U := {257239111}) h471 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s473 := next s472 1023410041 1 0 ({511705021} : Finset Nat)
private def t473 := 1023410041 :: t472
private theorem h473 : Tail s451 s473 t473 :=
  Tail.step (k := 1) (j := 0) (U := {511705021}) h472 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s474 := next s473 1028956441 1 0 ({514478221} : Finset Nat)
private def t474 := 1028956441 :: t473
private theorem h474 : Tail s451 s474 t474 :=
  Tail.step (k := 1) (j := 0) (U := {514478221}) h473 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s475 := next s474 1073733343 5 0 ({33554167} : Finset Nat)
private def t475 := 1073733343 :: t474
private theorem h475 : Tail s451 s475 t475 :=
  Tail.step (k := 5) (j := 0) (U := {33554167}) h474 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s476 := next s475 2057912881 1 0 ({1028956441} : Finset Nat)
private def t476 := 2057912881 :: t475
private theorem h476 : Tail s451 s476 t476 :=
  Tail.step (k := 1) (j := 0) (U := {1028956441}) h475 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s477 := next s476 2147477503 11 0 ({1048573} : Finset Nat)
private def t477 := 2147477503 :: t476
private theorem h477 : Tail s451 s477 t477 :=
  Tail.step (k := 11) (j := 0) (U := {1048573}) h476 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s478 := next s477 2147483647 31 0 (∅ : Finset Nat)
private def t478 := 2147483647 :: t477
private theorem h478 : Tail s451 s478 t478 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h477 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s479 := next s478 2885156863 19 0 ({5503} : Finset Nat)
private def t479 := 2885156863 :: t478
private theorem h479 : Tail s451 s479 t479 :=
  Tail.step (k := 19) (j := 0) (U := {5503}) h478 p2885156863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s480 := next s479 4115825761 1 0 ({2057912881} : Finset Nat)
private def t480 := 4115825761 :: t479
private theorem h480 : Tail s451 s480 t480 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h479 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s481 := next s480 8231651521 1 0 ({4115825761} : Finset Nat)
private def t481 := 8231651521 :: t480
private theorem h481 : Tail s451 s481 t481 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h480 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s482 := next s481 130996485247 7 0 ({1023410041} : Finset Nat)
private def t482 := 130996485247 :: t481
private theorem h482 : Tail s451 s482 t482 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h481 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s483 := next s482 137422045183 17 0 ({1048447} : Finset Nat)
private def t483 := 137422045183 :: t482
private theorem h483 : Tail s451 s483 t483 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h482 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s484 := next s483 149547771007 7 0 ({127,9199543} : Finset Nat)
private def t484 := 149547771007 :: t483
private theorem h484 : Tail s451 s484 t484 :=
  Tail.step (k := 7) (j := 0) (U := {127,9199543}) h483 p149547771007 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s485 := next s484 261992970493 1 0 ({130996485247} : Finset Nat)
private def t485 := 261992970493 :: t484
private theorem h485 : Tail s451 s485 t485 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h484 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s486 := next s485 299095542013 1 0 ({149547771007} : Finset Nat)
private def t486 := 299095542013 :: t485
private theorem h486 : Tail s451 s486 t486 :=
  Tail.step (k := 1) (j := 0) (U := {149547771007}) h485 p299095542013 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s487 := next s486 369300078463 7 0 ({2885156863} : Finset Nat)
private def t487 := 369300078463 :: t486
private theorem h487 : Tail s451 s487 t487 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h486 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s488 := next s487 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t488 := 1053651394687 :: t487
private theorem h488 : Tail s451 s488 t488 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h487 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s489 := next s488 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t489 := 1099376361463 :: t488
private theorem h489 : Tail s451 s489 t489 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h488 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s490 := next s489 2392764336103 3 0 ({299095542013} : Finset Nat)
private def t490 := 2392764336103 :: t489
private theorem h490 : Tail s451 s490 t490 :=
  Tail.step (k := 3) (j := 0) (U := {299095542013}) h489 p2392764336103 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s491 := next s490 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t491 := 8795010891703 :: t490
private theorem h491 : Tail s451 s491 t491 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h490 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s492 := next s491 35184094183423 15 0 ({1073733343} : Finset Nat)
private def t492 := 35184094183423 :: t491
private theorem h492 : Tail s451 s492 t492 :=
  Tail.step (k := 15) (j := 0) (U := {1073733343}) h491 p35184094183423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s493 := next s476 2147483647 31 0 (∅ : Finset Nat)
private def t493 := 2147483647 :: t476
private theorem h493 : Tail s451 s493 t493 :=
  Tail.step (k := 31) (j := 0) (U := ∅) h476 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s494 := next s493 2885156863 19 0 ({5503} : Finset Nat)
private def t494 := 2885156863 :: t493
private theorem h494 : Tail s451 s494 t494 :=
  Tail.step (k := 19) (j := 0) (U := {5503}) h493 p2885156863 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s495 := next s494 4115825761 1 0 ({2057912881} : Finset Nat)
private def t495 := 4115825761 :: t494
private theorem h495 : Tail s451 s495 t495 :=
  Tail.step (k := 1) (j := 0) (U := {2057912881}) h494 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s496 := next s495 8231651521 1 0 ({4115825761} : Finset Nat)
private def t496 := 8231651521 :: t495
private theorem h496 : Tail s451 s496 t496 :=
  Tail.step (k := 1) (j := 0) (U := {4115825761}) h495 p8231651521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s497 := next s496 130996485247 7 0 ({1023410041} : Finset Nat)
private def t497 := 130996485247 :: t496
private theorem h497 : Tail s451 s497 t497 :=
  Tail.step (k := 7) (j := 0) (U := {1023410041}) h496 p130996485247 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s498 := next s497 137422045183 17 0 ({1048447} : Finset Nat)
private def t498 := 137422045183 :: t497
private theorem h498 : Tail s451 s498 t498 :=
  Tail.step (k := 17) (j := 0) (U := {1048447}) h497 p137422045183 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s499 := next s498 149547771007 7 0 ({127,9199543} : Finset Nat)
private def t499 := 149547771007 :: t498
private theorem h499 : Tail s451 s499 t499 :=
  Tail.step (k := 7) (j := 0) (U := {127,9199543}) h498 p149547771007 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s500 := next s499 261992970493 1 0 ({130996485247} : Finset Nat)
private def t500 := 261992970493 :: t499
private theorem h500 : Tail s451 s500 t500 :=
  Tail.step (k := 1) (j := 0) (U := {130996485247}) h499 p261992970493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s501 := next s500 299095542013 1 0 ({149547771007} : Finset Nat)
private def t501 := 299095542013 :: t500
private theorem h501 : Tail s451 s501 t501 :=
  Tail.step (k := 1) (j := 0) (U := {149547771007}) h500 p299095542013 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s502 := next s501 369300078463 7 0 ({2885156863} : Finset Nat)
private def t502 := 369300078463 :: t501
private theorem h502 : Tail s451 s502 t502 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h501 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s503 := next s502 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t503 := 1053651394687 :: t502
private theorem h503 : Tail s451 s503 t503 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h502 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s504 := next s503 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t504 := 1099376361463 :: t503
private theorem h504 : Tail s451 s504 t504 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h503 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s505 := next s504 2392764336103 3 0 ({299095542013} : Finset Nat)
private def t505 := 2392764336103 :: t504
private theorem h505 : Tail s451 s505 t505 :=
  Tail.step (k := 3) (j := 0) (U := {299095542013}) h504 p2392764336103 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s506 := next s505 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t506 := 8795010891703 :: t505
private theorem h506 : Tail s451 s506 t506 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h505 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s507 := next s506 8796067856383 23 0 ({1048573} : Finset Nat)
private def t507 := 8796067856383 :: t506
private theorem h507 : Tail s451 s507 t507 :=
  Tail.step (k := 23) (j := 0) (U := {1048573}) h506 p8796067856383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s508 := next s507 35184094183423 15 0 ({1073733343} : Finset Nat)
private def t508 := 35184094183423 :: t507
private theorem h508 : Tail s451 s508 t508 :=
  Tail.step (k := 15) (j := 0) (U := {1073733343}) h507 p35184094183423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s509 := next s484 299095542013 1 0 ({149547771007} : Finset Nat)
private def t509 := 299095542013 :: t484
private theorem h509 : Tail s451 s509 t509 :=
  Tail.step (k := 1) (j := 0) (U := {149547771007}) h484 p299095542013 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s510 := next s509 369300078463 7 0 ({2885156863} : Finset Nat)
private def t510 := 369300078463 :: t509
private theorem h510 : Tail s451 s510 t510 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h509 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s511 := next s510 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t511 := 1053651394687 :: t510
private theorem h511 : Tail s451 s511 t511 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h510 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s512 := next s511 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t512 := 1099376361463 :: t511
private theorem h512 : Tail s451 s512 t512 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h511 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s513 := next s512 2392764336103 3 0 ({299095542013} : Finset Nat)
private def t513 := 2392764336103 :: t512
private theorem h513 : Tail s451 s513 t513 :=
  Tail.step (k := 3) (j := 0) (U := {299095542013}) h512 p2392764336103 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s514 := next s513 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t514 := 4191887527903 :: t513
private theorem h514 : Tail s451 s514 t514 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h513 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s515 := next s514 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t515 := 8795010891703 :: t514
private theorem h515 : Tail s451 s515 t515 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h514 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s516 := next s515 35184094183423 15 0 ({1073733343} : Finset Nat)
private def t516 := 35184094183423 :: t515
private theorem h516 : Tail s451 s516 t516 :=
  Tail.step (k := 15) (j := 0) (U := {1073733343}) h515 p35184094183423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s517 := next s499 299095542013 1 0 ({149547771007} : Finset Nat)
private def t517 := 299095542013 :: t499
private theorem h517 : Tail s451 s517 t517 :=
  Tail.step (k := 1) (j := 0) (U := {149547771007}) h499 p299095542013 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s518 := next s517 369300078463 7 0 ({2885156863} : Finset Nat)
private def t518 := 369300078463 :: t517
private theorem h518 : Tail s451 s518 t518 :=
  Tail.step (k := 7) (j := 0) (U := {2885156863}) h517 p369300078463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s519 := next s518 1053651394687 7 0 ({8231651521} : Finset Nat)
private def t519 := 1053651394687 :: t518
private theorem h519 : Tail s451 s519 t519 :=
  Tail.step (k := 7) (j := 0) (U := {8231651521}) h518 p1053651394687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s520 := next s519 1099376361463 3 0 ({137422045183} : Finset Nat)
private def t520 := 1099376361463 :: t519
private theorem h520 : Tail s451 s520 t520 :=
  Tail.step (k := 3) (j := 0) (U := {137422045183}) h519 p1099376361463 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s521 := next s520 2392764336103 3 0 ({299095542013} : Finset Nat)
private def t521 := 2392764336103 :: t520
private theorem h521 : Tail s451 s521 t521 :=
  Tail.step (k := 3) (j := 0) (U := {299095542013}) h520 p2392764336103 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s522 := next s521 4191887527903 5 0 ({130996485247} : Finset Nat)
private def t522 := 4191887527903 :: t521
private theorem h522 : Tail s451 s522 t522 :=
  Tail.step (k := 5) (j := 0) (U := {130996485247}) h521 p4191887527903 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s523 := next s522 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def t523 := 8795010891703 :: t522
private theorem h523 : Tail s451 s523 t523 :=
  Tail.step (k := 3) (j := 0) (U := {1099376361463}) h522 p8795010891703 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s524 := next s523 8796067856383 23 0 ({1048573} : Finset Nat)
private def t524 := 8796067856383 :: t523
private theorem h524 : Tail s451 s524 t524 :=
  Tail.step (k := 23) (j := 0) (U := {1048573}) h523 p8796067856383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s525 := next s524 35184094183423 15 0 ({1073733343} : Finset Nat)
private def t525 := 35184094183423 :: t524
private theorem h525 : Tail s451 s525 t525 :=
  Tail.step (k := 15) (j := 0) (U := {1073733343}) h524 p35184094183423 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def word191_0 := t46
private theorem complete191_0 : word191_0.length = 41 ∧ s46.remaining = 0
    ∧ s46.floor = 6511422029821 ∧ s46.scale < twiceK s46.threes s46.support := by
  decide +kernel

private theorem crossing191_0 (W : Position → Prop) (live : W base191)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix191 (EdgeLoss W) word191_0 :=
  Tail.edge_loss r5 live h46 complete191_0.2.2.2 (zero _ rfl)

private def word191_1 := t82
private theorem complete191_1 : word191_1.length = 41 ∧ s82.remaining = 0
    ∧ s82.floor = 6511422029821 ∧ s82.scale < twiceK s82.threes s82.support := by
  decide +kernel

private theorem crossing191_1 (W : Position → Prop) (live : W base191)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix191 (EdgeLoss W) word191_1 :=
  Tail.edge_loss r5 live h82 complete191_1.2.2.2 (zero _ rfl)

private def word191_2 := t90
private theorem complete191_2 : word191_2.length = 41 ∧ s90.remaining = 0
    ∧ s90.floor = 6511422029821 ∧ s90.scale < twiceK s90.threes s90.support := by
  decide +kernel

private theorem crossing191_2 (W : Position → Prop) (live : W base191)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix191 (EdgeLoss W) word191_2 :=
  Tail.edge_loss r5 live h90 complete191_2.2.2.2 (zero _ rfl)

private def word191_3 := t98
private theorem complete191_3 : word191_3.length = 41 ∧ s98.remaining = 0
    ∧ s98.floor = 6511422029821 ∧ s98.scale < twiceK s98.threes s98.support := by
  decide +kernel

private theorem crossing191_3 (W : Position → Prop) (live : W base191)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix191 (EdgeLoss W) word191_3 :=
  Tail.edge_loss r5 live h98 complete191_3.2.2.2 (zero _ rfl)

private def word257_0 := t140
private theorem complete257_0 : word257_0.length = 41 ∧ s140.remaining = 0
    ∧ s140.floor = 8795010891703 ∧ s140.scale < twiceK s140.threes s140.support := by
  decide +kernel

private theorem crossing257_0 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_0 :=
  Tail.edge_loss r99 live h140 complete257_0.2.2.2 (zero _ rfl)

private def word257_1 := t162
private theorem complete257_1 : word257_1.length = 41 ∧ s162.remaining = 0
    ∧ s162.floor = 8795010891703 ∧ s162.scale < twiceK s162.threes s162.support := by
  decide +kernel

private theorem crossing257_1 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_1 :=
  Tail.edge_loss r99 live h162 complete257_1.2.2.2 (zero _ rfl)

private def word257_2 := t166
private theorem complete257_2 : word257_2.length = 41 ∧ s166.remaining = 0
    ∧ s166.floor = 8795010891703 ∧ s166.scale < twiceK s166.threes s166.support := by
  decide +kernel

private theorem crossing257_2 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_2 :=
  Tail.edge_loss r99 live h166 complete257_2.2.2.2 (zero _ rfl)

private def word257_3 := t170
private theorem complete257_3 : word257_3.length = 41 ∧ s170.remaining = 0
    ∧ s170.floor = 8795010891703 ∧ s170.scale < twiceK s170.threes s170.support := by
  decide +kernel

private theorem crossing257_3 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_3 :=
  Tail.edge_loss r99 live h170 complete257_3.2.2.2 (zero _ rfl)

private def word257_4 := t193
private theorem complete257_4 : word257_4.length = 41 ∧ s193.remaining = 0
    ∧ s193.floor = 8795010891703 ∧ s193.scale < twiceK s193.threes s193.support := by
  decide +kernel

private theorem crossing257_4 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_4 :=
  Tail.edge_loss r99 live h193 complete257_4.2.2.2 (zero _ rfl)

private def word257_5 := t216
private theorem complete257_5 : word257_5.length = 41 ∧ s216.remaining = 0
    ∧ s216.floor = 8795010891703 ∧ s216.scale < twiceK s216.threes s216.support := by
  decide +kernel

private theorem crossing257_5 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_5 :=
  Tail.edge_loss r99 live h216 complete257_5.2.2.2 (zero _ rfl)

private def word257_6 := t220
private theorem complete257_6 : word257_6.length = 41 ∧ s220.remaining = 0
    ∧ s220.floor = 8795010891703 ∧ s220.scale < twiceK s220.threes s220.support := by
  decide +kernel

private theorem crossing257_6 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_6 :=
  Tail.edge_loss r99 live h220 complete257_6.2.2.2 (zero _ rfl)

private def word257_7 := t224
private theorem complete257_7 : word257_7.length = 41 ∧ s224.remaining = 0
    ∧ s224.floor = 8795010891703 ∧ s224.scale < twiceK s224.threes s224.support := by
  decide +kernel

private theorem crossing257_7 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_7 :=
  Tail.edge_loss r99 live h224 complete257_7.2.2.2 (zero _ rfl)

private def word257_8 := t232
private theorem complete257_8 : word257_8.length = 41 ∧ s232.remaining = 0
    ∧ s232.floor = 8795010891703 ∧ s232.scale < twiceK s232.threes s232.support := by
  decide +kernel

private theorem crossing257_8 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_8 :=
  Tail.edge_loss r99 live h232 complete257_8.2.2.2 (zero _ rfl)

private def word257_9 := t240
private theorem complete257_9 : word257_9.length = 41 ∧ s240.remaining = 0
    ∧ s240.floor = 8795010891703 ∧ s240.scale < twiceK s240.threes s240.support := by
  decide +kernel

private theorem crossing257_9 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_9 :=
  Tail.edge_loss r99 live h240 complete257_9.2.2.2 (zero _ rfl)

private def word257_10 := t245
private theorem complete257_10 : word257_10.length = 41 ∧ s245.remaining = 0
    ∧ s245.floor = 8795010891703 ∧ s245.scale < twiceK s245.threes s245.support := by
  decide +kernel

private theorem crossing257_10 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_10 :=
  Tail.edge_loss r99 live h245 complete257_10.2.2.2 (zero _ rfl)

private def word257_11 := t250
private theorem complete257_11 : word257_11.length = 41 ∧ s250.remaining = 0
    ∧ s250.floor = 8795010891703 ∧ s250.scale < twiceK s250.threes s250.support := by
  decide +kernel

private theorem crossing257_11 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_11 :=
  Tail.edge_loss r99 live h250 complete257_11.2.2.2 (zero _ rfl)

private def word257_12 := t291
private theorem complete257_12 : word257_12.length = 41 ∧ s291.remaining = 0
    ∧ s291.floor = 8795010891703 ∧ s291.scale < twiceK s291.threes s291.support := by
  decide +kernel

private theorem crossing257_12 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_12 :=
  Tail.edge_loss r99 live h291 complete257_12.2.2.2 (zero _ rfl)

private def word257_13 := t315
private theorem complete257_13 : word257_13.length = 41 ∧ s315.remaining = 0
    ∧ s315.floor = 8795010891703 ∧ s315.scale < twiceK s315.threes s315.support := by
  decide +kernel

private theorem crossing257_13 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_13 :=
  Tail.edge_loss r99 live h315 complete257_13.2.2.2 (zero _ rfl)

private def word257_14 := t321
private theorem complete257_14 : word257_14.length = 41 ∧ s321.remaining = 0
    ∧ s321.floor = 8795010891703 ∧ s321.scale < twiceK s321.threes s321.support := by
  decide +kernel

private theorem crossing257_14 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_14 :=
  Tail.edge_loss r99 live h321 complete257_14.2.2.2 (zero _ rfl)

private def word257_15 := t327
private theorem complete257_15 : word257_15.length = 41 ∧ s327.remaining = 0
    ∧ s327.floor = 8795010891703 ∧ s327.scale < twiceK s327.threes s327.support := by
  decide +kernel

private theorem crossing257_15 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_15 :=
  Tail.edge_loss r99 live h327 complete257_15.2.2.2 (zero _ rfl)

private def word257_16 := t348
private theorem complete257_16 : word257_16.length = 41 ∧ s348.remaining = 0
    ∧ s348.floor = 8795010891703 ∧ s348.scale < twiceK s348.threes s348.support := by
  decide +kernel

private theorem crossing257_16 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_16 :=
  Tail.edge_loss r99 live h348 complete257_16.2.2.2 (zero _ rfl)

private def word257_17 := t370
private theorem complete257_17 : word257_17.length = 41 ∧ s370.remaining = 0
    ∧ s370.floor = 8795010891703 ∧ s370.scale < twiceK s370.threes s370.support := by
  decide +kernel

private theorem crossing257_17 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_17 :=
  Tail.edge_loss r99 live h370 complete257_17.2.2.2 (zero _ rfl)

private def word257_18 := t375
private theorem complete257_18 : word257_18.length = 41 ∧ s375.remaining = 0
    ∧ s375.floor = 8795010891703 ∧ s375.scale < twiceK s375.threes s375.support := by
  decide +kernel

private theorem crossing257_18 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_18 :=
  Tail.edge_loss r99 live h375 complete257_18.2.2.2 (zero _ rfl)

private def word257_19 := t380
private theorem complete257_19 : word257_19.length = 41 ∧ s380.remaining = 0
    ∧ s380.floor = 8795010891703 ∧ s380.scale < twiceK s380.threes s380.support := by
  decide +kernel

private theorem crossing257_19 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_19 :=
  Tail.edge_loss r99 live h380 complete257_19.2.2.2 (zero _ rfl)

private def word257_20 := t418
private theorem complete257_20 : word257_20.length = 41 ∧ s418.remaining = 0
    ∧ s418.floor = 8795010891703 ∧ s418.scale < twiceK s418.threes s418.support := by
  decide +kernel

private theorem crossing257_20 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_20 :=
  Tail.edge_loss r99 live h418 complete257_20.2.2.2 (zero _ rfl)

private def word257_21 := t440
private theorem complete257_21 : word257_21.length = 41 ∧ s440.remaining = 0
    ∧ s440.floor = 8795010891703 ∧ s440.scale < twiceK s440.threes s440.support := by
  decide +kernel

private theorem crossing257_21 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_21 :=
  Tail.edge_loss r99 live h440 complete257_21.2.2.2 (zero _ rfl)

private def word257_22 := t445
private theorem complete257_22 : word257_22.length = 41 ∧ s445.remaining = 0
    ∧ s445.floor = 8795010891703 ∧ s445.scale < twiceK s445.threes s445.support := by
  decide +kernel

private theorem crossing257_22 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_22 :=
  Tail.edge_loss r99 live h445 complete257_22.2.2.2 (zero _ rfl)

private def word257_23 := t450
private theorem complete257_23 : word257_23.length = 41 ∧ s450.remaining = 0
    ∧ s450.floor = 8795010891703 ∧ s450.scale < twiceK s450.threes s450.support := by
  decide +kernel

private theorem crossing257_23 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix257 (EdgeLoss W) word257_23 :=
  Tail.edge_loss r99 live h450 complete257_23.2.2.2 (zero _ rfl)

private def word281_0 := t492
private theorem complete281_0 : word281_0.length = 41 ∧ s492.remaining = 0
    ∧ s492.floor = 35184094183423 ∧ s492.scale < twiceK s492.threes s492.support := by
  decide +kernel

private theorem crossing281_0 (W : Position → Prop) (live : W base281)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix281 (EdgeLoss W) word281_0 :=
  Tail.edge_loss r451 live h492 complete281_0.2.2.2 (zero _ rfl)

private def word281_1 := t508
private theorem complete281_1 : word281_1.length = 41 ∧ s508.remaining = 0
    ∧ s508.floor = 35184094183423 ∧ s508.scale < twiceK s508.threes s508.support := by
  decide +kernel

private theorem crossing281_1 (W : Position → Prop) (live : W base281)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix281 (EdgeLoss W) word281_1 :=
  Tail.edge_loss r451 live h508 complete281_1.2.2.2 (zero _ rfl)

private def word281_2 := t516
private theorem complete281_2 : word281_2.length = 41 ∧ s516.remaining = 0
    ∧ s516.floor = 35184094183423 ∧ s516.scale < twiceK s516.threes s516.support := by
  decide +kernel

private theorem crossing281_2 (W : Position → Prop) (live : W base281)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix281 (EdgeLoss W) word281_2 :=
  Tail.edge_loss r451 live h516 complete281_2.2.2.2 (zero _ rfl)

private def word281_3 := t525
private theorem complete281_3 : word281_3.length = 41 ∧ s525.remaining = 0
    ∧ s525.floor = 35184094183423 ∧ s525.scale < twiceK s525.threes s525.support := by
  decide +kernel

private theorem crossing281_3 (W : Position → Prop) (live : W base281)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    WithinTail prefix281 (EdgeLoss W) word281_3 :=
  Tail.edge_loss r451 live h525 complete281_3.2.2.2 (zero _ rfl)

def words191 : List (List Nat) := [word191_0,word191_1,word191_2,word191_3]
theorem distinct191 : words191.length = 4 ∧ words191.Nodup := by decide +kernel

theorem crossings191 (W : Position → Prop) (live : W base191)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) {word : List Nat}
    (member : word ∈ words191) : WithinTail prefix191 (EdgeLoss W) word := by
  simp only [words191, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact crossing191_0 W live zero
  · exact crossing191_1 W live zero
  · exact crossing191_2 W live zero
  · exact crossing191_3 W live zero

#print axioms coordinates191
#print axioms distinct191
#print axioms crossings191

def words257 : List (List Nat) := [word257_0,word257_1,word257_2,word257_3,word257_4,word257_5,word257_6,word257_7,word257_8,word257_9,word257_10,word257_11,word257_12,word257_13,word257_14,word257_15,word257_16,word257_17,word257_18,word257_19,word257_20,word257_21,word257_22,word257_23]
theorem distinct257 : words257.length = 24 ∧ words257.Nodup := by decide +kernel

theorem crossings257 (W : Position → Prop) (live : W base257)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) {word : List Nat}
    (member : word ∈ words257) : WithinTail prefix257 (EdgeLoss W) word := by
  simp only [words257, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact crossing257_0 W live zero
  · exact crossing257_1 W live zero
  · exact crossing257_2 W live zero
  · exact crossing257_3 W live zero
  · exact crossing257_4 W live zero
  · exact crossing257_5 W live zero
  · exact crossing257_6 W live zero
  · exact crossing257_7 W live zero
  · exact crossing257_8 W live zero
  · exact crossing257_9 W live zero
  · exact crossing257_10 W live zero
  · exact crossing257_11 W live zero
  · exact crossing257_12 W live zero
  · exact crossing257_13 W live zero
  · exact crossing257_14 W live zero
  · exact crossing257_15 W live zero
  · exact crossing257_16 W live zero
  · exact crossing257_17 W live zero
  · exact crossing257_18 W live zero
  · exact crossing257_19 W live zero
  · exact crossing257_20 W live zero
  · exact crossing257_21 W live zero
  · exact crossing257_22 W live zero
  · exact crossing257_23 W live zero

#print axioms coordinates257
#print axioms distinct257
#print axioms crossings257

def words281 : List (List Nat) := [word281_0,word281_1,word281_2,word281_3]
theorem distinct281 : words281.length = 4 ∧ words281.Nodup := by decide +kernel

theorem crossings281 (W : Position → Prop) (live : W base281)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) {word : List Nat}
    (member : word ∈ words281) : WithinTail prefix281 (EdgeLoss W) word := by
  simp only [words281, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact crossing281_0 W live zero
  · exact crossing281_1 W live zero
  · exact crossing281_2 W live zero
  · exact crossing281_3 W live zero

#print axioms coordinates281
#print axioms distinct281
#print axioms crossings281

end MathFleet.W406.FullFuel.SharpChildren

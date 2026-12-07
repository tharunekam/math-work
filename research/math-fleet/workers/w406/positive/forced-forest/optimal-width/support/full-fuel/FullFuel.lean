import MathFleet.W406.RegisteredEndpoint
import MathFleet.W406.LucasArithmetic.PrimalityAPI

/-! Full length of a nonterminal arithmetic history from the registered
finite-43 state. TheBarLab supplied the recurrence, W43/W36 the search
and W114 the original checked-arithmetic design. Price and cutoff
conditions restrict this larger arithmetic relation. -/

namespace MathFleet.W406.FullFuel
open Finset MathFleet.W406.RegisteredEndpoint
open MathFleet.W406.PrimeCertificates MathFleet.W406.TraceRatio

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
private theorem p103 : Nat.Prime 103 :=
  certify_of_checks 103 5 [2,3,17] ⟨p2, ⟨p3, ⟨p17, True.intro⟩⟩⟩ (by decide +kernel)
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
private theorem p173 : Nat.Prime 173 :=
  certify_of_checks 173 2 [2,2,43] ⟨p2, ⟨p2, ⟨p43, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certify_of_checks 191 19 [2,5,19] ⟨p2, ⟨p5, ⟨p19, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certify_of_checks 197 2 [2,2,7,7] ⟨p2, ⟨p2, ⟨p7, ⟨p7, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certify_of_checks 233 3 [2,2,2,29] ⟨p2, ⟨p2, ⟨p2, ⟨p29, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certify_of_checks 239 7 [2,7,17] ⟨p2, ⟨p7, ⟨p17, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certify_of_checks 257 3 [2,2,2,2,2,2,2,2] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certify_of_checks 307 5 [2,3,3,17] ⟨p2, ⟨p3, ⟨p3, ⟨p17, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certify_of_checks 331 3 [2,3,5,11] ⟨p2, ⟨p3, ⟨p5, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certify_of_checks 379 2 [2,3,3,3,7] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certify_of_checks 383 5 [2,191] ⟨p2, ⟨p191, True.intro⟩⟩ (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certify_of_checks 509 2 [2,2,127] ⟨p2, ⟨p2, ⟨p127, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certify_of_checks 593 3 [2,2,2,2,37] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p37, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certify_of_checks 659 2 [2,7,47] ⟨p2, ⟨p7, ⟨p47, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certify_of_checks 661 2 [2,2,3,5,11] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p11, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certify_of_checks 751 3 [2,3,5,5,5] ⟨p2, ⟨p3, ⟨p5, ⟨p5, ⟨p5, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certify_of_checks 757 2 [2,2,3,3,3,7] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certify_of_checks 823 3 [2,3,137] ⟨p2, ⟨p3, ⟨p137, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certify_of_checks 829 2 [2,2,3,3,23] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p23, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certify_of_checks 859 2 [2,3,11,13] ⟨p2, ⟨p3, ⟨p11, ⟨p13, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certify_of_checks 907 2 [2,3,151] ⟨p2, ⟨p3, ⟨p151, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certify_of_checks 929 3 [2,2,2,2,2,29] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p29, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certify_of_checks 1019 2 [2,509] ⟨p2, ⟨p509, True.intro⟩⟩ (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certify_of_checks 1151 17 [2,5,5,23] ⟨p2, ⟨p5, ⟨p5, ⟨p23, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certify_of_checks 1181 7 [2,2,5,59] ⟨p2, ⟨p2, ⟨p5, ⟨p59, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certify_of_checks 1187 2 [2,593] ⟨p2, ⟨p593, True.intro⟩⟩ (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certify_of_checks 1321 13 [2,2,2,3,5,11] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p11, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certify_of_checks 1409 3 [2,2,2,2,2,2,2,11] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p11, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certify_of_checks 1531 2 [2,3,3,5,17] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certify_of_checks 1607 5 [2,11,73] ⟨p2, ⟨p11, ⟨p73, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certify_of_checks 1669 2 [2,2,3,139] ⟨p2, ⟨p2, ⟨p3, ⟨p139, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certify_of_checks 1693 2 [2,2,3,3,47] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p47, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certify_of_checks 2039 7 [2,1019] ⟨p2, ⟨p1019, True.intro⟩⟩ (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certify_of_checks 2423 5 [2,7,173] ⟨p2, ⟨p7, ⟨p173, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certify_of_checks 2797 2 [2,2,3,233] ⟨p2, ⟨p2, ⟨p3, ⟨p233, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certify_of_checks 3061 6 [2,2,3,3,5,17] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certify_of_checks 3407 5 [2,13,131] ⟨p2, ⟨p13, ⟨p131, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certify_of_checks 3631 15 [2,3,5,11,11] ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p11, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certify_of_checks 3967 6 [2,3,661] ⟨p2, ⟨p3, ⟨p661, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certify_of_checks 4831 3 [2,3,5,7,23] ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p23, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certify_of_checks 5503 3 [2,3,7,131] ⟨p2, ⟨p3, ⟨p7, ⟨p131, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certify_of_checks 5849 3 [2,2,2,17,43] ⟨p2, ⟨p2, ⟨p2, ⟨p17, ⟨p43, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certify_of_checks 6007 3 [2,3,7,11,13] ⟨p2, ⟨p3, ⟨p7, ⟨p11, ⟨p13, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certify_of_checks 6121 7 [2,2,2,3,3,5,17] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certify_of_checks 7933 2 [2,2,3,661] ⟨p2, ⟨p2, ⟨p3, ⟨p661, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certify_of_checks 8191 17 [2,3,3,5,7,13] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8849 : Nat.Prime 8849 :=
  certify_of_checks 8849 3 [2,2,2,2,7,79] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p7, ⟨p79, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p9661 : Nat.Prime 9661 :=
  certify_of_checks 9661 2 [2,2,3,5,7,23] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p23, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certify_of_checks 11149 10 [2,2,3,929] ⟨p2, ⟨p2, ⟨p3, ⟨p929, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certify_of_checks 11699 2 [2,5849] ⟨p2, ⟨p5849, True.intro⟩⟩ (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certify_of_checks 12241 7 [2,2,2,2,3,3,5,17] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p17443 : Nat.Prime 17443 :=
  certify_of_checks 17443 2 [2,3,3,3,17,19] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p17, ⟨p19, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p21491 : Nat.Prime 21491 :=
  certify_of_checks 21491 2 [2,5,7,307] ⟨p2, ⟨p5, ⟨p7, ⟨p307, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  certify_of_checks 23399 17 [2,11699] ⟨p2, ⟨p11699, True.intro⟩⟩ (by decide +kernel)
private theorem p29077 : Nat.Prime 29077 :=
  certify_of_checks 29077 2 [2,2,3,2423] ⟨p2, ⟨p2, ⟨p3, ⟨p2423, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p49741 : Nat.Prime 49741 :=
  certify_of_checks 49741 2 [2,2,3,5,829] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p829, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p73141 : Nat.Prime 73141 :=
  certify_of_checks 73141 7 [2,2,3,5,23,53] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p23, ⟨p53, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p90127 : Nat.Prime 90127 :=
  certify_of_checks 90127 3 [2,3,3,3,1669] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p1669, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p131071 : Nat.Prime 131071 :=
  certify_of_checks 131071 3 [2,3,5,17,257] ⟨p2, ⟨p3, ⟨p5, ⟨p17, ⟨p257, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p243077 : Nat.Prime 243077 :=
  certify_of_checks 243077 2 [2,2,67,907] ⟨p2, ⟨p2, ⟨p67, ⟨p907, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p261433 : Nat.Prime 261433 :=
  certify_of_checks 261433 10 [2,2,2,3,3,3631] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3631, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p391711 : Nat.Prime 391711 :=
  certify_of_checks 391711 11 [2,3,5,11,1187] ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p1187, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p524287 : Nat.Prime 524287 :=
  certify_of_checks 524287 3 [2,3,3,3,7,19,73] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p19, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p602047 : Nat.Prime 602047 :=
  certify_of_checks 602047 5 [2,3,3,3,11149] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p11149, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p783421 : Nat.Prime 783421 :=
  certify_of_checks 783421 2 [2,2,3,5,11,1187] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p1187, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1015423 : Nat.Prime 1015423 :=
  certify_of_checks 1015423 3 [2,3,83,2039] ⟨p2, ⟨p3, ⟨p83, ⟨p2039, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p1048447 : Nat.Prime 1048447 :=
  certify_of_checks 1048447 5 [2,3,3,7,53,157] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p53, ⟨p157, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1048573 : Nat.Prime 1048573 :=
  certify_of_checks 1048573 2 [2,2,3,3,3,7,19,73] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p19, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1397761 : Nat.Prime 1397761 :=
  certify_of_checks 1397761 11 [2,2,2,2,2,2,2,2,2,2,3,5,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1685503 : Nat.Prime 1685503 :=
  certify_of_checks 1685503 3 [2,3,3,3,7,7,7,7,13] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p7, ⟨p7, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2795521 : Nat.Prime 2795521 :=
  certify_of_checks 2795521 37 [2,2,2,2,2,2,2,2,2,2,2,3,5,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4194271 : Nat.Prime 4194271 :=
  certify_of_checks 4194271 6 [2,3,3,5,29,1607] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p29, ⟨p1607, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5591041 : Nat.Prime 5591041 :=
  certify_of_checks 5591041 37 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6267367 : Nat.Prime 6267367 :=
  certify_of_checks 6267367 3 [2,3,3,7,49741] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p49741, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8123383 : Nat.Prime 8123383 :=
  certify_of_checks 8123383 3 [2,3,3,3,17,8849] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p17, ⟨p8849, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8356489 : Nat.Prime 8356489 :=
  certify_of_checks 8356489 13 [2,2,2,3,7,49741] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p7, ⟨p49741, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p10695389 : Nat.Prime 10695389 :=
  certify_of_checks 10695389 2 [2,2,11,243077] ⟨p2, ⟨p2, ⟨p11, ⟨p243077, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p26663183 : Nat.Prime 26663183 :=
  certify_of_checks 26663183 5 [2,7,13,43,3407] ⟨p2, ⟨p7, ⟨p13, ⟨p43, ⟨p3407, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p33425957 : Nat.Prime 33425957 :=
  certify_of_checks 33425957 2 [2,2,8356489] ⟨p2, ⟨p2, ⟨p8356489, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p33554167 : Nat.Prime 33554167 :=
  certify_of_checks 33554167 3 [2,3,239,23399] ⟨p2, ⟨p3, ⟨p239, ⟨p23399, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p49209343 : Nat.Prime 49209343 :=
  certify_of_checks 49209343 3 [2,3,7,13,90127] ⟨p2, ⟨p3, ⟨p7, ⟨p13, ⟨p90127, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p112259333 : Nat.Prime 112259333 :=
  certify_of_checks 112259333 2 [2,2,37,659,1151] ⟨p2, ⟨p2, ⟨p37, ⟨p659, ⟨p1151, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p130042153 : Nat.Prime 130042153 :=
  certify_of_checks 130042153 7 [2,2,2,3,3,3,602047] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p602047, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p200555743 : Nat.Prime 200555743 :=
  certify_of_checks 200555743 17 [2,3,33425957] ⟨p2, ⟨p3, ⟨p33425957, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1073733343 : Nat.Prime 1073733343 :=
  certify_of_checks 1073733343 6 [2,3,11,757,21491] ⟨p2, ⟨p3, ⟨p11, ⟨p757, ⟨p21491, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1604445943 : Nat.Prime 1604445943 :=
  certify_of_checks 1604445943 3 [2,3,11,83,173,1693] ⟨p2, ⟨p3, ⟨p11, ⟨p83, ⟨p173, ⟨p1693, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2147477503 : Nat.Prime 2147477503 :=
  certify_of_checks 2147477503 5 [2,3,17,17,71,17443] ⟨p2, ⟨p3, ⟨p17, ⟨p17, ⟨p71, ⟨p17443, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2147483647 : Nat.Prime 2147483647 :=
  certify_of_checks 2147483647 7 [2,3,3,7,11,31,151,331] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p11, ⟨p31, ⟨p151, ⟨p331, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p11450451967 : Nat.Prime 11450451967 :=
  certify_of_checks 11450451967 3 [2,3,17,112259333] ⟨p2, ⟨p3, ⟨p17, ⟨p112259333, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p59533454161 : Nat.Prime 59533454161 :=
  certify_of_checks 59533454161 7 [2,2,2,2,3,3,5,53,1181,1321] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p53, ⟨p1181, ⟨p1321, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p137422045183 : Nat.Prime 137422045183 :=
  certify_of_checks 137422045183 3 [2,3,859,26663183] ⟨p2, ⟨p3, ⟨p859, ⟨p26663183, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p651557299693 : Nat.Prime 651557299693 :=
  certify_of_checks 651557299693 2 [2,2,3,13,379,379,29077] ⟨p2, ⟨p2, ⟨p3, ⟨p13, ⟨p379, ⟨p379, ⟨p29077, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1099376361463 : Nat.Prime 1099376361463 :=
  certify_of_checks 1099376361463 3 [2,3,1409,130042153] ⟨p2, ⟨p3, ⟨p1409, ⟨p130042153, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p8795010891703 : Nat.Prime 8795010891703 :=
  certify_of_checks 8795010891703 3 [2,3,7,7,2797,10695389] ⟨p2, ⟨p3, ⟨p7, ⟨p7, ⟨p2797, ⟨p10695389, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p35184094183423 : Nat.Prime 35184094183423 :=
  certify_of_checks 35184094183423 6 [2,3,3,3,651557299693] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p651557299693, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p70368542818303 : Nat.Prime 70368542818303 :=
  certify_of_checks 70368542818303 3 [2,3,197,59533454161] ⟨p2, ⟨p3, ⟨p197, ⟨p59533454161, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p140198625760597 : Nat.Prime 140198625760597 :=
  certify_of_checks 140198625760597 5 [2,2,3,13,47,73141,261433] ⟨p2, ⟨p2, ⟨p3, ⟨p13, ⟨p47, ⟨p73141, ⟨p261433, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p841191754563583 : Nat.Prime 841191754563583 :=
  certify_of_checks 841191754563583 5 [2,3,140198625760597] ⟨p2, ⟨p3, ⟨p140198625760597, True.intro⟩⟩⟩ (by decide +kernel)

inductive NonterminalPrefixes : Position → List Nat → Prop
  | root (strict : start.scale < twiceK start.threes start.support) : NonterminalPrefixes start []
  | step {s : Position} {ps : List Nat} {p k j : Nat} {U : Finset Nat}
      (before : NonterminalPrefixes s ps) (run : Run (next s p k j U) (p :: ps))
      (strict : (next s p k j U).scale < twiceK (next s p k j U).threes (next s p k j U).support) :
      NonterminalPrefixes (next s p k j U) (p :: ps)

private def s0 := start
private def w0 : List Nat := []
private theorem r0 : Run s0 w0 := .root
private theorem nt0 : NonterminalPrefixes s0 w0 := .root (by decide +kernel)

private def s1 := next s0 47 4 1 (∅ : Finset Nat)
private def w1 := 47 :: w0
private theorem r1 : Run s1 w1 :=
  Run.step (k := 4) (j := 1) (U := ∅) r0 p47 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt1 : NonterminalPrefixes s1 w1 :=
  NonterminalPrefixes.step (k := 4) (j := 1) (U := ∅) nt0 r1 (by decide +kernel)

private def s2 := next s1 103 3 0 ({13} : Finset Nat)
private def w2 := 103 :: w1
private theorem r2 : Run s2 w2 :=
  Run.step (k := 3) (j := 0) (U := {13}) r1 p103 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt2 : NonterminalPrefixes s2 w2 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {13}) nt1 r2 (by decide +kernel)

private def s3 := next s2 127 7 0 (∅ : Finset Nat)
private def w3 := 127 :: w2
private theorem r3 : Run s3 w3 :=
  Run.step (k := 7) (j := 0) (U := ∅) r2 p127 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt3 : NonterminalPrefixes s3 w3 :=
  NonterminalPrefixes.step (k := 7) (j := 0) (U := ∅) nt2 r3 (by decide +kernel)

private def s4 := next s3 151 3 0 ({19} : Finset Nat)
private def w4 := 151 :: w3
private theorem r4 : Run s4 w4 :=
  Run.step (k := 3) (j := 0) (U := {19}) r3 p151 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt4 : NonterminalPrefixes s4 w4 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {19}) nt3 r4 (by decide +kernel)

private def s5 := next s4 383 7 1 (∅ : Finset Nat)
private def w5 := 383 :: w4
private theorem r5 : Run s5 w5 :=
  Run.step (k := 7) (j := 1) (U := ∅) r4 p383 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt5 : NonterminalPrefixes s5 w5 :=
  NonterminalPrefixes.step (k := 7) (j := 1) (U := ∅) nt4 r5 (by decide +kernel)

private def s6 := next s5 751 4 0 ({47} : Finset Nat)
private def w6 := 751 :: w5
private theorem r6 : Run s6 w6 :=
  Run.step (k := 4) (j := 0) (U := {47}) r5 p751 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt6 : NonterminalPrefixes s6 w6 :=
  NonterminalPrefixes.step (k := 4) (j := 0) (U := {47}) nt5 r6 (by decide +kernel)

private def s7 := next s6 823 3 0 ({103} : Finset Nat)
private def w7 := 823 :: w6
private theorem r7 : Run s7 w7 :=
  Run.step (k := 3) (j := 0) (U := {103}) r6 p823 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt7 : NonterminalPrefixes s7 w7 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {103}) nt6 r7 (by decide +kernel)

private def s8 := next s7 1531 2 0 ({383} : Finset Nat)
private def w8 := 1531 :: w7
private theorem r8 : Run s8 w8 :=
  Run.step (k := 2) (j := 0) (U := {383}) r7 p1531 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt8 : NonterminalPrefixes s8 w8 :=
  NonterminalPrefixes.step (k := 2) (j := 0) (U := {383}) nt7 r8 (by decide +kernel)

private def s9 := next s8 3061 1 0 ({1531} : Finset Nat)
private def w9 := 3061 :: w8
private theorem r9 : Run s9 w9 :=
  Run.step (k := 1) (j := 0) (U := {1531}) r8 p3061 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt9 : NonterminalPrefixes s9 w9 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {1531}) nt8 r9 (by decide +kernel)

private def s10 := next s9 3967 7 0 ({31} : Finset Nat)
private def w10 := 3967 :: w9
private theorem r10 : Run s10 w10 :=
  Run.step (k := 7) (j := 0) (U := {31}) r9 p3967 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt10 : NonterminalPrefixes s10 w10 :=
  NonterminalPrefixes.step (k := 7) (j := 0) (U := {31}) nt9 r10 (by decide +kernel)

private def s11 := next s10 4831 5 0 ({151} : Finset Nat)
private def w11 := 4831 :: w10
private theorem r11 : Run s11 w11 :=
  Run.step (k := 5) (j := 0) (U := {151}) r10 p4831 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt11 : NonterminalPrefixes s11 w11 :=
  NonterminalPrefixes.step (k := 5) (j := 0) (U := {151}) nt10 r11 (by decide +kernel)

private def s12 := next s11 5503 7 0 ({43} : Finset Nat)
private def w12 := 5503 :: w11
private theorem r12 : Run s12 w12 :=
  Run.step (k := 7) (j := 0) (U := {43}) r11 p5503 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt12 : NonterminalPrefixes s12 w12 :=
  NonterminalPrefixes.step (k := 7) (j := 0) (U := {43}) nt11 r12 (by decide +kernel)

private def s13 := next s12 6007 3 0 ({751} : Finset Nat)
private def w13 := 6007 :: w12
private theorem r13 : Run s13 w13 :=
  Run.step (k := 3) (j := 0) (U := {751}) r12 p6007 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt13 : NonterminalPrefixes s13 w13 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {751}) nt12 r13 (by decide +kernel)

private def s14 := next s13 6121 1 0 ({3061} : Finset Nat)
private def w14 := 6121 :: w13
private theorem r14 : Run s14 w14 :=
  Run.step (k := 1) (j := 0) (U := {3061}) r13 p6121 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt14 : NonterminalPrefixes s14 w14 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {3061}) nt13 r14 (by decide +kernel)

private def s15 := next s14 7933 1 0 ({3967} : Finset Nat)
private def w15 := 7933 :: w14
private theorem r15 : Run s15 w15 :=
  Run.step (k := 1) (j := 0) (U := {3967}) r14 p7933 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt15 : NonterminalPrefixes s15 w15 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {3967}) nt14 r15 (by decide +kernel)

private def s16 := next s15 8191 13 0 (∅ : Finset Nat)
private def w16 := 8191 :: w15
private theorem r16 : Run s16 w16 :=
  Run.step (k := 13) (j := 0) (U := ∅) r15 p8191 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt16 : NonterminalPrefixes s16 w16 :=
  NonterminalPrefixes.step (k := 13) (j := 0) (U := ∅) nt15 r16 (by decide +kernel)

private def s17 := next s16 9661 1 0 ({4831} : Finset Nat)
private def w17 := 9661 :: w16
private theorem r17 : Run s17 w17 :=
  Run.step (k := 1) (j := 0) (U := {4831}) r16 p9661 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt17 : NonterminalPrefixes s17 w17 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {4831}) nt16 r17 (by decide +kernel)

private def s18 := next s17 12241 1 0 ({6121} : Finset Nat)
private def w18 := 12241 :: w17
private theorem r18 : Run s18 w18 :=
  Run.step (k := 1) (j := 0) (U := {6121}) r17 p12241 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt18 : NonterminalPrefixes s18 w18 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {6121}) nt17 r18 (by decide +kernel)

private def s19 := next s18 131071 17 0 (∅ : Finset Nat)
private def w19 := 131071 :: w18
private theorem r19 : Run s19 w19 :=
  Run.step (k := 17) (j := 0) (U := ∅) r18 p131071 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt19 : NonterminalPrefixes s19 w19 :=
  NonterminalPrefixes.step (k := 17) (j := 0) (U := ∅) nt18 r19 (by decide +kernel)

private def s20 := next s19 391711 5 0 ({12241} : Finset Nat)
private def w20 := 391711 :: w19
private theorem r20 : Run s20 w20 :=
  Run.step (k := 5) (j := 0) (U := {12241}) r19 p391711 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt20 : NonterminalPrefixes s20 w20 :=
  NonterminalPrefixes.step (k := 5) (j := 0) (U := {12241}) nt19 r20 (by decide +kernel)

private def s21 := next s20 524287 19 0 (∅ : Finset Nat)
private def w21 := 524287 :: w20
private theorem r21 : Run s21 w21 :=
  Run.step (k := 19) (j := 0) (U := ∅) r20 p524287 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt21 : NonterminalPrefixes s21 w21 :=
  NonterminalPrefixes.step (k := 19) (j := 0) (U := ∅) nt20 r21 (by decide +kernel)

private def s22 := next s21 783421 1 0 ({391711} : Finset Nat)
private def w22 := 783421 :: w21
private theorem r22 : Run s22 w22 :=
  Run.step (k := 1) (j := 0) (U := {391711}) r21 p783421 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt22 : NonterminalPrefixes s22 w22 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {391711}) nt21 r22 (by decide +kernel)

private def s23 := next s22 1015423 7 0 ({7933} : Finset Nat)
private def w23 := 1015423 :: w22
private theorem r23 : Run s23 w23 :=
  Run.step (k := 7) (j := 0) (U := {7933}) r22 p1015423 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt23 : NonterminalPrefixes s23 w23 :=
  NonterminalPrefixes.step (k := 7) (j := 0) (U := {7933}) nt22 r23 (by decide +kernel)

private def s24 := next s23 1048447 7 0 ({8191} : Finset Nat)
private def w24 := 1048447 :: w23
private theorem r24 : Run s24 w24 :=
  Run.step (k := 7) (j := 0) (U := {8191}) r23 p1048447 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt24 : NonterminalPrefixes s24 w24 :=
  NonterminalPrefixes.step (k := 7) (j := 0) (U := {8191}) nt23 r24 (by decide +kernel)

private def s25 := next s24 1048573 1 0 ({524287} : Finset Nat)
private def w25 := 1048573 :: w24
private theorem r25 : Run s25 w25 :=
  Run.step (k := 1) (j := 0) (U := {524287}) r24 p1048573 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt25 : NonterminalPrefixes s25 w25 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {524287}) nt24 r25 (by decide +kernel)

private def s26 := next s25 1397761 1 0 ({127,5503} : Finset Nat)
private def w26 := 1397761 :: w25
private theorem r26 : Run s26 w26 :=
  Run.step (k := 1) (j := 0) (U := {127,5503}) r25 p1397761 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt26 : NonterminalPrefixes s26 w26 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {127,5503}) nt25 r26 (by decide +kernel)

private def s27 := next s26 1685503 11 0 ({823} : Finset Nat)
private def w27 := 1685503 :: w26
private theorem r27 : Run s27 w27 :=
  Run.step (k := 11) (j := 0) (U := {823}) r26 p1685503 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt27 : NonterminalPrefixes s27 w27 :=
  NonterminalPrefixes.step (k := 11) (j := 0) (U := {823}) nt26 r27 (by decide +kernel)

private def s28 := next s27 2795521 1 0 ({1397761} : Finset Nat)
private def w28 := 2795521 :: w27
private theorem r28 : Run s28 w28 :=
  Run.step (k := 1) (j := 0) (U := {1397761}) r27 p2795521 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt28 : NonterminalPrefixes s28 w28 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {1397761}) nt27 r28 (by decide +kernel)

private def s29 := next s28 4194271 5 0 ({131071} : Finset Nat)
private def w29 := 4194271 :: w28
private theorem r29 : Run s29 w29 :=
  Run.step (k := 5) (j := 0) (U := {131071}) r28 p4194271 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt29 : NonterminalPrefixes s29 w29 :=
  NonterminalPrefixes.step (k := 5) (j := 0) (U := {131071}) nt28 r29 (by decide +kernel)

private def s30 := next s29 5591041 1 0 ({2795521} : Finset Nat)
private def w30 := 5591041 :: w29
private theorem r30 : Run s30 w30 :=
  Run.step (k := 1) (j := 0) (U := {2795521}) r29 p5591041 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt30 : NonterminalPrefixes s30 w30 :=
  NonterminalPrefixes.step (k := 1) (j := 0) (U := {2795521}) nt29 r30 (by decide +kernel)

private def s31 := next s30 6267367 3 0 ({783421} : Finset Nat)
private def w31 := 6267367 :: w30
private theorem r31 : Run s31 w31 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r30 p6267367 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt31 : NonterminalPrefixes s31 w31 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {783421}) nt30 r31 (by decide +kernel)

private def s32 := next s31 8123383 3 0 ({1015423} : Finset Nat)
private def w32 := 8123383 :: w31
private theorem r32 : Run s32 w32 :=
  Run.step (k := 3) (j := 0) (U := {1015423}) r31 p8123383 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt32 : NonterminalPrefixes s32 w32 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {1015423}) nt31 r32 (by decide +kernel)

private def s33 := next s32 33554167 3 0 ({4194271} : Finset Nat)
private def w33 := 33554167 :: w32
private theorem r33 : Run s33 w33 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r32 p33554167 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt33 : NonterminalPrefixes s33 w33 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {4194271}) nt32 r33 (by decide +kernel)

private def s34 := next s33 49209343 13 0 ({6007} : Finset Nat)
private def w34 := 49209343 :: w33
private theorem r34 : Run s34 w34 :=
  Run.step (k := 13) (j := 0) (U := {6007}) r33 p49209343 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt34 : NonterminalPrefixes s34 w34 :=
  NonterminalPrefixes.step (k := 13) (j := 0) (U := {6007}) nt33 r34 (by decide +kernel)

private def s35 := next s34 200555743 5 0 ({6267367} : Finset Nat)
private def w35 := 200555743 :: w34
private theorem r35 : Run s35 w35 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r34 p200555743 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt35 : NonterminalPrefixes s35 w35 :=
  NonterminalPrefixes.step (k := 5) (j := 0) (U := {6267367}) nt34 r35 (by decide +kernel)

private def s36 := next s35 1073733343 5 0 ({33554167} : Finset Nat)
private def w36 := 1073733343 :: w35
private theorem r36 : Run s36 w36 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r35 p1073733343 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt36 : NonterminalPrefixes s36 w36 :=
  NonterminalPrefixes.step (k := 5) (j := 0) (U := {33554167}) nt35 r36 (by decide +kernel)

private def s37 := next s36 1604445943 3 0 ({200555743} : Finset Nat)
private def w37 := 1604445943 :: w36
private theorem r37 : Run s37 w37 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r36 p1604445943 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt37 : NonterminalPrefixes s37 w37 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {200555743}) nt36 r37 (by decide +kernel)

private def s38 := next s37 2147477503 11 0 ({1048573} : Finset Nat)
private def w38 := 2147477503 :: w37
private theorem r38 : Run s38 w38 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r37 p2147477503 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt38 : NonterminalPrefixes s38 w38 :=
  NonterminalPrefixes.step (k := 11) (j := 0) (U := {1048573}) nt37 r38 (by decide +kernel)

private def s39 := next s38 2147483647 31 0 (∅ : Finset Nat)
private def w39 := 2147483647 :: w38
private theorem r39 : Run s39 w39 :=
  Run.step (k := 31) (j := 0) (U := ∅) r38 p2147483647 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt39 : NonterminalPrefixes s39 w39 :=
  NonterminalPrefixes.step (k := 31) (j := 0) (U := ∅) nt38 r39 (by decide +kernel)

private def s40 := next s39 11450451967 11 0 ({5591041} : Finset Nat)
private def w40 := 11450451967 :: w39
private theorem r40 : Run s40 w40 :=
  Run.step (k := 11) (j := 0) (U := {5591041}) r39 p11450451967 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt40 : NonterminalPrefixes s40 w40 :=
  NonterminalPrefixes.step (k := 11) (j := 0) (U := {5591041}) nt39 r40 (by decide +kernel)

private def s41 := next s40 137422045183 17 0 ({1048447} : Finset Nat)
private def w41 := 137422045183 :: w40
private theorem r41 : Run s41 w41 :=
  Run.step (k := 17) (j := 0) (U := {1048447}) r40 p137422045183 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt41 : NonterminalPrefixes s41 w41 :=
  NonterminalPrefixes.step (k := 17) (j := 0) (U := {1048447}) nt40 r41 (by decide +kernel)

private def s42 := next s41 1099376361463 3 0 ({137422045183} : Finset Nat)
private def w42 := 1099376361463 :: w41
private theorem r42 : Run s42 w42 :=
  Run.step (k := 3) (j := 0) (U := {137422045183}) r41 p1099376361463 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt42 : NonterminalPrefixes s42 w42 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {137422045183}) nt41 r42 (by decide +kernel)

private def s43 := next s42 8795010891703 3 0 ({1099376361463} : Finset Nat)
private def w43 := 8795010891703 :: w42
private theorem r43 : Run s43 w43 :=
  Run.step (k := 3) (j := 0) (U := {1099376361463}) r42 p8795010891703 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt43 : NonterminalPrefixes s43 w43 :=
  NonterminalPrefixes.step (k := 3) (j := 0) (U := {1099376361463}) nt42 r43 (by decide +kernel)

private def s44 := next s43 35184094183423 15 0 ({1073733343} : Finset Nat)
private def w44 := 35184094183423 :: w43
private theorem r44 : Run s44 w44 :=
  Run.step (k := 15) (j := 0) (U := {1073733343}) r43 p35184094183423 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt44 : NonterminalPrefixes s44 w44 :=
  NonterminalPrefixes.step (k := 15) (j := 0) (U := {1073733343}) nt43 r44 (by decide +kernel)

private def s45 := next s44 70368542818303 15 0 ({2147477503} : Finset Nat)
private def w45 := 70368542818303 :: w44
private theorem r45 : Run s45 w45 :=
  Run.step (k := 15) (j := 0) (U := {2147477503}) r44 p70368542818303 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt45 : NonterminalPrefixes s45 w45 :=
  NonterminalPrefixes.step (k := 15) (j := 0) (U := {2147477503}) nt44 r45 (by decide +kernel)

private def s46 := next s45 841191754563583 19 0 ({1604445943} : Finset Nat)
private def w46 := 841191754563583 :: w45
private theorem r46 : Run s46 w46 :=
  Run.step (k := 19) (j := 0) (U := {1604445943}) r45 p841191754563583 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem nt46 : NonterminalPrefixes s46 w46 :=
  NonterminalPrefixes.step (k := 19) (j := 0) (U := {1604445943}) nt45 r46 (by decide +kernel)

def fullWord : List Nat := w46
def endpoint : Position := s46
theorem full_path : NonterminalPrefixes endpoint fullWord := nt46
theorem endpoint_empty : endpoint.remaining = 0 := rfl

theorem nonterminal_at_zero : ∃ (s : Position) (ps : List Nat),
    Run s ps ∧ NonterminalPrefixes s ps ∧ ps.length = 46 ∧ s.remaining = 0 ∧
    s.threes = 0 ∧ s.floor = 841191754563583 ∧ s.scale < twiceK s.threes s.support :=
  ⟨s46, w46, r46, nt46, rfl, rfl, rfl, rfl, by decide +kernel⟩

#print axioms nonterminal_at_zero
end MathFleet.W406.FullFuel

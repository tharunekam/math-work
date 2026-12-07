import MathFleet.W406.RegisteredCutoff
import MathFleet.W406.TerminalPersistence
import MathFleet.W406.LucasArithmetic.PrimalityAPI

/-! Nine distinct nonterminal arithmetic histories for the registered finite-43 state.
Each uses all 46 edges and reaches prime 4115825761. Their finite optimality is
a separate numerical result. TheBarLab supplied the recurrence, W43/W36 the
search root, and W114 the original exact-arithmetic proof design. -/

namespace MathFleet.W406.FullFuel.Sharp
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
private theorem p61 : Nat.Prime 61 :=
  certify_of_checks 61 2 [2,2,3,5] ⟨p2, ⟨p2, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p71 : Nat.Prime 71 :=
  certify_of_checks 71 7 [2,5,7] ⟨p2, ⟨p5, ⟨p7, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p73 : Nat.Prime 73 :=
  certify_of_checks 73 5 [2,2,2,3,3] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p83 : Nat.Prime 83 :=
  certify_of_checks 83 2 [2,41] ⟨p2, ⟨p41, True.intro⟩⟩ (by decide +kernel)
private theorem p89 : Nat.Prime 89 :=
  certify_of_checks 89 3 [2,2,2,11] ⟨p2, ⟨p2, ⟨p2, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certify_of_checks 101 2 [2,2,5,5] ⟨p2, ⟨p2, ⟨p5, ⟨p5, True.intro⟩⟩⟩⟩ (by decide +kernel)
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
private theorem p179 : Nat.Prime 179 :=
  certify_of_checks 179 2 [2,89] ⟨p2, ⟨p89, True.intro⟩⟩ (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certify_of_checks 181 2 [2,2,3,3,5] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certify_of_checks 191 19 [2,5,19] ⟨p2, ⟨p5, ⟨p19, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certify_of_checks 239 7 [2,7,17] ⟨p2, ⟨p7, ⟨p17, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certify_of_checks 257 3 [2,2,2,2,2,2,2,2] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certify_of_checks 307 5 [2,3,3,17] ⟨p2, ⟨p3, ⟨p3, ⟨p17, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certify_of_checks 331 3 [2,3,5,11] ⟨p2, ⟨p3, ⟨p5, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certify_of_checks 383 5 [2,191] ⟨p2, ⟨p191, True.intro⟩⟩ (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certify_of_checks 463 3 [2,3,7,11] ⟨p2, ⟨p3, ⟨p7, ⟨p11, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certify_of_checks 541 2 [2,2,3,3,3,5] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p5, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certify_of_checks 557 2 [2,2,139] ⟨p2, ⟨p2, ⟨p139, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certify_of_checks 593 3 [2,2,2,2,37] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p37, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certify_of_checks 751 3 [2,3,5,5,5] ⟨p2, ⟨p3, ⟨p5, ⟨p5, ⟨p5, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certify_of_checks 757 2 [2,2,3,3,3,7] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certify_of_checks 829 2 [2,2,3,3,23] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p23, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certify_of_checks 1187 2 [2,593] ⟨p2, ⟨p593, True.intro⟩⟩ (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certify_of_checks 1531 2 [2,3,3,5,17] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certify_of_checks 1607 5 [2,11,73] ⟨p2, ⟨p11, ⟨p73, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certify_of_checks 1693 2 [2,2,3,3,47] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p47, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certify_of_checks 3061 6 [2,2,3,3,5,17] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certify_of_checks 4831 3 [2,3,5,7,23] ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p23, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certify_of_checks 5153 5 [2,2,2,2,2,7,23] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p7, ⟨p23, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certify_of_checks 5503 3 [2,3,7,131] ⟨p2, ⟨p3, ⟨p7, ⟨p131, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certify_of_checks 5849 3 [2,2,2,17,43] ⟨p2, ⟨p2, ⟨p2, ⟨p17, ⟨p43, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certify_of_checks 6121 7 [2,2,2,3,3,5,17] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8081 : Nat.Prime 8081 :=
  certify_of_checks 8081 3 [2,2,2,2,5,101] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p101, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certify_of_checks 8191 17 [2,3,3,5,7,13] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certify_of_checks 8737 5 [2,2,2,2,2,3,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certify_of_checks 11699 2 [2,5849] ⟨p2, ⟨p5849, True.intro⟩⟩ (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certify_of_checks 12241 7 [2,2,2,2,3,3,5,17] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p17, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p16381 : Nat.Prime 16381 :=
  certify_of_checks 16381 2 [2,2,3,3,5,7,13] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p17443 : Nat.Prime 17443 :=
  certify_of_checks 17443 2 [2,3,3,3,17,19] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p17, ⟨p19, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p18521 : Nat.Prime 18521 :=
  certify_of_checks 18521 3 [2,2,2,5,463] ⟨p2, ⟨p2, ⟨p2, ⟨p5, ⟨p463, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p21491 : Nat.Prime 21491 :=
  certify_of_checks 21491 2 [2,5,7,307] ⟨p2, ⟨p5, ⟨p7, ⟨p307, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  certify_of_checks 23399 17 [2,11699] ⟨p2, ⟨p11699, True.intro⟩⟩ (by decide +kernel)
private theorem p40813 : Nat.Prime 40813 :=
  certify_of_checks 40813 2 [2,2,3,19,179] ⟨p2, ⟨p2, ⟨p3, ⟨p19, ⟨p179, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p47903 : Nat.Prime 47903 :=
  certify_of_checks 47903 7 [2,43,557] ⟨p2, ⟨p43, ⟨p557, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p49741 : Nat.Prime 49741 :=
  certify_of_checks 49741 2 [2,2,3,5,829] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p829, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p85447 : Nat.Prime 85447 :=
  certify_of_checks 85447 3 [2,3,3,47,101] ⟨p2, ⟨p3, ⟨p3, ⟨p47, ⟨p101, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p131071 : Nat.Prime 131071 :=
  certify_of_checks 131071 3 [2,3,5,17,257] ⟨p2, ⟨p3, ⟨p5, ⟨p17, ⟨p257, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p154591 : Nat.Prime 154591 :=
  certify_of_checks 154591 6 [2,3,5,5153] ⟨p2, ⟨p3, ⟨p5, ⟨p5153, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p262111 : Nat.Prime 262111 :=
  certify_of_checks 262111 13 [2,3,5,8737] ⟨p2, ⟨p3, ⟨p5, ⟨p8737, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p370421 : Nat.Prime 370421 :=
  certify_of_checks 370421 2 [2,2,5,18521] ⟨p2, ⟨p2, ⟨p5, ⟨p18521, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p391711 : Nat.Prime 391711 :=
  certify_of_checks 391711 11 [2,3,5,11,1187] ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p1187, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p524221 : Nat.Prime 524221 :=
  certify_of_checks 524221 2 [2,2,3,5,8737] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p8737, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p524287 : Nat.Prime 524287 :=
  certify_of_checks 524287 3 [2,3,3,3,7,19,73] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p19, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p783421 : Nat.Prime 783421 :=
  certify_of_checks 783421 2 [2,2,3,5,11,1187] ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p1187, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1048447 : Nat.Prime 1048447 :=
  certify_of_checks 1048447 5 [2,3,3,7,53,157] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p53, ⟨p157, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1048573 : Nat.Prime 1048573 :=
  certify_of_checks 1048573 2 [2,2,3,3,3,7,19,73] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p7, ⟨p19, ⟨p73, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1236727 : Nat.Prime 1236727 :=
  certify_of_checks 1236727 3 [2,3,3,127,541] ⟨p2, ⟨p3, ⟨p3, ⟨p127, ⟨p541, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1367153 : Nat.Prime 1367153 :=
  certify_of_checks 1367153 3 [2,2,2,2,85447] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p85447, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p1397761 : Nat.Prime 1397761 :=
  certify_of_checks 1397761 11 [2,2,2,2,2,2,2,2,2,2,3,5,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2096893 : Nat.Prime 2096893 :=
  certify_of_checks 2096893 2 [2,2,3,3,7,53,157] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p53, ⟨p157, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2473453 : Nat.Prime 2473453 :=
  certify_of_checks 2473453 2 [2,2,3,3,127,541] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p127, ⟨p541, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2734307 : Nat.Prime 2734307 :=
  certify_of_checks 2734307 2 [2,1367153] ⟨p2, ⟨p1367153, True.intro⟩⟩ (by decide +kernel)
private theorem p2795521 : Nat.Prime 2795521 :=
  certify_of_checks 2795521 37 [2,2,2,2,2,2,2,2,2,2,2,3,5,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4194271 : Nat.Prime 4194271 :=
  certify_of_checks 4194271 6 [2,3,3,5,29,1607] ⟨p2, ⟨p3, ⟨p3, ⟨p5, ⟨p29, ⟨p1607, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p5591041 : Nat.Prime 5591041 :=
  certify_of_checks 5591041 37 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,13] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p7, ⟨p13, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6152191 : Nat.Prime 6152191 :=
  certify_of_checks 6152191 11 [2,3,5,11,103,181] ⟨p2, ⟨p3, ⟨p5, ⟨p11, ⟨p103, ⟨p181, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p6267367 : Nat.Prime 6267367 :=
  certify_of_checks 6267367 3 [2,3,3,7,49741] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p49741, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p7995391 : Nat.Prime 7995391 :=
  certify_of_checks 7995391 3 [2,3,5,13,13,19,83] ⟨p2, ⟨p3, ⟨p5, ⟨p13, ⟨p13, ⟨p19, ⟨p83, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8356489 : Nat.Prime 8356489 :=
  certify_of_checks 8356489 13 [2,2,2,3,7,49741] ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p7, ⟨p49741, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p8528417 : Nat.Prime 8528417 :=
  certify_of_checks 8528417 3 [2,2,2,2,2,13,13,19,83] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p13, ⟨p13, ⟨p19, ⟨p83, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p33425957 : Nat.Prime 33425957 :=
  certify_of_checks 33425957 2 [2,2,8356489] ⟨p2, ⟨p2, ⟨p8356489, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p33548287 : Nat.Prime 33548287 :=
  certify_of_checks 33548287 3 [2,3,137,40813] ⟨p2, ⟨p3, ⟨p137, ⟨p40813, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p33554167 : Nat.Prime 33554167 :=
  certify_of_checks 33554167 3 [2,3,239,23399] ⟨p2, ⟨p3, ⟨p239, ⟨p23399, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p49217527 : Nat.Prime 49217527 :=
  certify_of_checks 49217527 5 [2,3,3,2734307] ⟨p2, ⟨p3, ⟨p3, ⟨p2734307, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p89456671 : Nat.Prime 89456671 :=
  certify_of_checks 89456671 15 [2,3,3,3,5,41,8081] ⟨p2, ⟨p3, ⟨p3, ⟨p3, ⟨p5, ⟨p41, ⟨p8081, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p98435053 : Nat.Prime 98435053 :=
  certify_of_checks 98435053 5 [2,2,3,3,2734307] ⟨p2, ⟨p2, ⟨p3, ⟨p3, ⟨p2734307, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p200555743 : Nat.Prime 200555743 :=
  certify_of_checks 200555743 17 [2,3,33425957] ⟨p2, ⟨p3, ⟨p33425957, True.intro⟩⟩⟩ (by decide +kernel)
private theorem p255852511 : Nat.Prime 255852511 :=
  certify_of_checks 255852511 3 [2,3,5,8528417] ⟨p2, ⟨p3, ⟨p5, ⟨p8528417, True.intro⟩⟩⟩⟩ (by decide +kernel)
private theorem p257239111 : Nat.Prime 257239111 :=
  certify_of_checks 257239111 15 [2,3,5,179,47903] ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p357826687 : Nat.Prime 357826687 :=
  certify_of_checks 357826687 3 [2,3,7,23,370421] ⟨p2, ⟨p3, ⟨p7, ⟨p23, ⟨p370421, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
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
private theorem p1604445943 : Nat.Prime 1604445943 :=
  certify_of_checks 1604445943 3 [2,3,11,83,173,1693] ⟨p2, ⟨p3, ⟨p11, ⟨p83, ⟨p173, ⟨p1693, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2057912881 : Nat.Prime 2057912881 :=
  certify_of_checks 2057912881 11 [2,2,2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2147477503 : Nat.Prime 2147477503 :=
  certify_of_checks 2147477503 5 [2,3,17,17,71,17443] ⟨p2, ⟨p3, ⟨p17, ⟨p17, ⟨p71, ⟨p17443, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p2147483647 : Nat.Prime 2147483647 :=
  certify_of_checks 2147483647 7 [2,3,3,7,11,31,151,331] ⟨p2, ⟨p3, ⟨p3, ⟨p7, ⟨p11, ⟨p31, ⟨p151, ⟨p331, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem p4115825761 : Nat.Prime 4115825761 :=
  certify_of_checks 4115825761 14 [2,2,2,2,2,3,5,179,47903] ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p2, ⟨p3, ⟨p5, ⟨p179, ⟨p47903, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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

private def s5 := next s4 383 7 1 (∅ : Finset Nat)
private def w5 := 383 :: w4
private theorem r5 : Run s5 w5 :=
  Run.step (k := 7) (j := 1) (U := ∅) r4 p383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s6 := next s5 751 4 0 ({47} : Finset Nat)
private def w6 := 751 :: w5
private theorem r6 : Run s6 w6 :=
  Run.step (k := 4) (j := 0) (U := {47}) r5 p751 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s7 := next s6 1531 2 0 ({383} : Finset Nat)
private def w7 := 1531 :: w6
private theorem r7 : Run s7 w7 :=
  Run.step (k := 2) (j := 0) (U := {383}) r6 p1531 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s8 := next s7 3061 1 0 ({1531} : Finset Nat)
private def w8 := 3061 :: w7
private theorem r8 : Run s8 w8 :=
  Run.step (k := 1) (j := 0) (U := {1531}) r7 p3061 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s9 := next s8 4831 5 0 ({151} : Finset Nat)
private def w9 := 4831 :: w8
private theorem r9 : Run s9 w9 :=
  Run.step (k := 5) (j := 0) (U := {151}) r8 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s10 := next s9 5503 7 0 ({43} : Finset Nat)
private def w10 := 5503 :: w9
private theorem r10 : Run s10 w10 :=
  Run.step (k := 7) (j := 0) (U := {43}) r9 p5503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s11 := next s10 6121 1 0 ({3061} : Finset Nat)
private def w11 := 6121 :: w10
private theorem r11 : Run s11 w11 :=
  Run.step (k := 1) (j := 0) (U := {3061}) r10 p6121 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s12 := next s11 8191 13 0 (∅ : Finset Nat)
private def w12 := 8191 :: w11
private theorem r12 : Run s12 w12 :=
  Run.step (k := 13) (j := 0) (U := ∅) r11 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s13 := next s12 12241 1 0 ({6121} : Finset Nat)
private def w13 := 12241 :: w12
private theorem r13 : Run s13 w13 :=
  Run.step (k := 1) (j := 0) (U := {6121}) r12 p12241 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s14 := next s13 131071 17 0 (∅ : Finset Nat)
private def w14 := 131071 :: w13
private theorem r14 : Run s14 w14 :=
  Run.step (k := 17) (j := 0) (U := ∅) r13 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s15 := next s14 154591 5 0 ({4831} : Finset Nat)
private def w15 := 154591 :: w14
private theorem r15 : Run s15 w15 :=
  Run.step (k := 5) (j := 0) (U := {4831}) r14 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s16 := next s15 262111 5 0 ({8191} : Finset Nat)
private def w16 := 262111 :: w15
private theorem r16 : Run s16 w16 :=
  Run.step (k := 5) (j := 0) (U := {8191}) r15 p262111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s17 := next s16 391711 5 0 ({12241} : Finset Nat)
private def w17 := 391711 :: w16
private theorem r17 : Run s17 w17 :=
  Run.step (k := 5) (j := 0) (U := {12241}) r16 p391711 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s18 := next s17 524221 1 0 ({262111} : Finset Nat)
private def w18 := 524221 :: w17
private theorem r18 : Run s18 w18 :=
  Run.step (k := 1) (j := 0) (U := {262111}) r17 p524221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s19 := next s18 524287 19 0 (∅ : Finset Nat)
private def w19 := 524287 :: w18
private theorem r19 : Run s19 w19 :=
  Run.step (k := 19) (j := 0) (U := ∅) r18 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s20 := next s19 783421 1 0 ({391711} : Finset Nat)
private def w20 := 783421 :: w19
private theorem r20 : Run s20 w20 :=
  Run.step (k := 1) (j := 0) (U := {391711}) r19 p783421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s21 := next s20 1048573 1 0 ({524287} : Finset Nat)
private def w21 := 1048573 :: w20
private theorem r21 : Run s21 w21 :=
  Run.step (k := 1) (j := 0) (U := {524287}) r20 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s22 := next s21 1236727 3 0 ({154591} : Finset Nat)
private def w22 := 1236727 :: w21
private theorem r22 : Run s22 w22 :=
  Run.step (k := 3) (j := 0) (U := {154591}) r21 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s23 := next s22 1397761 1 0 ({5503,127} : Finset Nat)
private def w23 := 1397761 :: w22
private theorem r23 : Run s23 w23 :=
  Run.step (k := 1) (j := 0) (U := {5503,127}) r22 p1397761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s24 := next s23 2473453 1 0 ({1236727} : Finset Nat)
private def w24 := 2473453 :: w23
private theorem r24 : Run s24 w24 :=
  Run.step (k := 1) (j := 0) (U := {1236727}) r23 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s25 := next s24 2795521 1 0 ({1397761} : Finset Nat)
private def w25 := 2795521 :: w24
private theorem r25 : Run s25 w25 :=
  Run.step (k := 1) (j := 0) (U := {1397761}) r24 p2795521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s26 := next s25 4194271 5 0 ({131071} : Finset Nat)
private def w26 := 4194271 :: w25
private theorem r26 : Run s26 w26 :=
  Run.step (k := 5) (j := 0) (U := {131071}) r25 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s27 := next s26 5591041 1 0 ({2795521} : Finset Nat)
private def w27 := 5591041 :: w26
private theorem r27 : Run s27 w27 :=
  Run.step (k := 1) (j := 0) (U := {2795521}) r26 p5591041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s28 := next s27 6152191 13 0 ({751} : Finset Nat)
private def w28 := 6152191 :: w27
private theorem r28 : Run s28 w28 :=
  Run.step (k := 13) (j := 0) (U := {751}) r27 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s29 := next s28 6267367 3 0 ({783421} : Finset Nat)
private def w29 := 6267367 :: w28
private theorem r29 : Run s29 w29 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r28 p6267367 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s30 := next s29 7995391 17 0 ({61} : Finset Nat)
private def w30 := 7995391 :: w29
private theorem r30 : Run s30 w30 :=
  Run.step (k := 17) (j := 0) (U := {61}) r29 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s31 := next s30 33554167 3 0 ({4194271} : Finset Nat)
private def w31 := 33554167 :: w30
private theorem r31 : Run s31 w31 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r30 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s32 := next s31 49217527 3 0 ({6152191} : Finset Nat)
private def w32 := 49217527 :: w31
private theorem r32 : Run s32 w32 :=
  Run.step (k := 3) (j := 0) (U := {6152191}) r31 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s33 := next s32 98435053 1 0 ({49217527} : Finset Nat)
private def w33 := 98435053 :: w32
private theorem r33 : Run s33 w33 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r32 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s34 := next s33 200555743 5 0 ({6267367} : Finset Nat)
private def w34 := 200555743 :: w33
private theorem r34 : Run s34 w34 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r33 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s35 := next s34 255852511 5 0 ({7995391} : Finset Nat)
private def w35 := 255852511 :: w34
private theorem r35 : Run s35 w35 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r34 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s36 := next s35 257239111 3 0 ({2473453,13} : Finset Nat)
private def w36 := 257239111 :: w35
private theorem r36 : Run s36 w36 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r35 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s37 := next s36 511705021 1 0 ({255852511} : Finset Nat)
private def w37 := 511705021 :: w36
private theorem r37 : Run s37 w37 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r36 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s38 := next s37 514478221 1 0 ({257239111} : Finset Nat)
private def w38 := 514478221 :: w37
private theorem r38 : Run s38 w38 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r37 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s39 := next s38 1023410041 1 0 ({511705021} : Finset Nat)
private def w39 := 1023410041 :: w38
private theorem r39 : Run s39 w39 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r38 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s40 := next s39 1028956441 1 0 ({514478221} : Finset Nat)
private def w40 := 1028956441 :: w39
private theorem r40 : Run s40 w40 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r39 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s41 := next s40 1073733343 5 0 ({33554167} : Finset Nat)
private def w41 := 1073733343 :: w40
private theorem r41 : Run s41 w41 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r40 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s42 := next s41 1604445943 3 0 ({200555743} : Finset Nat)
private def w42 := 1604445943 :: w41
private theorem r42 : Run s42 w42 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r41 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s43 := next s42 2057912881 1 0 ({1028956441} : Finset Nat)
private def w43 := 2057912881 :: w42
private theorem r43 : Run s43 w43 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r42 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s44 := next s43 2147477503 11 0 ({1048573} : Finset Nat)
private def w44 := 2147477503 :: w43
private theorem r44 : Run s44 w44 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r43 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s45 := next s44 2147483647 31 0 (∅ : Finset Nat)
private def w45 := 2147483647 :: w44
private theorem r45 : Run s45 w45 :=
  Run.step (k := 31) (j := 0) (U := ∅) r44 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s46 := next s45 4115825761 1 0 ({2057912881} : Finset Nat)
private def w46 := 4115825761 :: w45
private theorem r46 : Run s46 w46 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r45 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s47 := next s15 391711 5 0 ({12241} : Finset Nat)
private def w47 := 391711 :: w15
private theorem r47 : Run s47 w47 :=
  Run.step (k := 5) (j := 0) (U := {12241}) r15 p391711 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s48 := next s47 524287 19 0 (∅ : Finset Nat)
private def w48 := 524287 :: w47
private theorem r48 : Run s48 w48 :=
  Run.step (k := 19) (j := 0) (U := ∅) r47 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s49 := next s48 783421 1 0 ({391711} : Finset Nat)
private def w49 := 783421 :: w48
private theorem r49 : Run s49 w49 :=
  Run.step (k := 1) (j := 0) (U := {391711}) r48 p783421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s50 := next s49 1048447 7 0 ({8191} : Finset Nat)
private def w50 := 1048447 :: w49
private theorem r50 : Run s50 w50 :=
  Run.step (k := 7) (j := 0) (U := {8191}) r49 p1048447 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s51 := next s50 1048573 1 0 ({524287} : Finset Nat)
private def w51 := 1048573 :: w50
private theorem r51 : Run s51 w51 :=
  Run.step (k := 1) (j := 0) (U := {524287}) r50 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s52 := next s51 1236727 3 0 ({154591} : Finset Nat)
private def w52 := 1236727 :: w51
private theorem r52 : Run s52 w52 :=
  Run.step (k := 3) (j := 0) (U := {154591}) r51 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s53 := next s52 1397761 1 0 ({5503,127} : Finset Nat)
private def w53 := 1397761 :: w52
private theorem r53 : Run s53 w53 :=
  Run.step (k := 1) (j := 0) (U := {5503,127}) r52 p1397761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s54 := next s53 2096893 1 0 ({1048447} : Finset Nat)
private def w54 := 2096893 :: w53
private theorem r54 : Run s54 w54 :=
  Run.step (k := 1) (j := 0) (U := {1048447}) r53 p2096893 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s55 := next s54 2473453 1 0 ({1236727} : Finset Nat)
private def w55 := 2473453 :: w54
private theorem r55 : Run s55 w55 :=
  Run.step (k := 1) (j := 0) (U := {1236727}) r54 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s56 := next s55 2795521 1 0 ({1397761} : Finset Nat)
private def w56 := 2795521 :: w55
private theorem r56 : Run s56 w56 :=
  Run.step (k := 1) (j := 0) (U := {1397761}) r55 p2795521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s57 := next s56 4194271 5 0 ({131071} : Finset Nat)
private def w57 := 4194271 :: w56
private theorem r57 : Run s57 w57 :=
  Run.step (k := 5) (j := 0) (U := {131071}) r56 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s58 := next s57 5591041 1 0 ({2795521} : Finset Nat)
private def w58 := 5591041 :: w57
private theorem r58 : Run s58 w58 :=
  Run.step (k := 1) (j := 0) (U := {2795521}) r57 p5591041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s59 := next s58 6152191 13 0 ({751} : Finset Nat)
private def w59 := 6152191 :: w58
private theorem r59 : Run s59 w59 :=
  Run.step (k := 13) (j := 0) (U := {751}) r58 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s60 := next s59 6267367 3 0 ({783421} : Finset Nat)
private def w60 := 6267367 :: w59
private theorem r60 : Run s60 w60 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r59 p6267367 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s61 := next s60 7995391 17 0 ({61} : Finset Nat)
private def w61 := 7995391 :: w60
private theorem r61 : Run s61 w61 :=
  Run.step (k := 17) (j := 0) (U := {61}) r60 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s62 := next s61 33554167 3 0 ({4194271} : Finset Nat)
private def w62 := 33554167 :: w61
private theorem r62 : Run s62 w62 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r61 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s63 := next s62 49217527 3 0 ({6152191} : Finset Nat)
private def w63 := 49217527 :: w62
private theorem r63 : Run s63 w63 :=
  Run.step (k := 3) (j := 0) (U := {6152191}) r62 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s64 := next s63 98435053 1 0 ({49217527} : Finset Nat)
private def w64 := 98435053 :: w63
private theorem r64 : Run s64 w64 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r63 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s65 := next s64 200555743 5 0 ({6267367} : Finset Nat)
private def w65 := 200555743 :: w64
private theorem r65 : Run s65 w65 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r64 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s66 := next s65 255852511 5 0 ({7995391} : Finset Nat)
private def w66 := 255852511 :: w65
private theorem r66 : Run s66 w66 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r65 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s67 := next s66 257239111 3 0 ({2473453,13} : Finset Nat)
private def w67 := 257239111 :: w66
private theorem r67 : Run s67 w67 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r66 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s68 := next s67 511705021 1 0 ({255852511} : Finset Nat)
private def w68 := 511705021 :: w67
private theorem r68 : Run s68 w68 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r67 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s69 := next s68 514478221 1 0 ({257239111} : Finset Nat)
private def w69 := 514478221 :: w68
private theorem r69 : Run s69 w69 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r68 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s70 := next s69 1023410041 1 0 ({511705021} : Finset Nat)
private def w70 := 1023410041 :: w69
private theorem r70 : Run s70 w70 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r69 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s71 := next s70 1028956441 1 0 ({514478221} : Finset Nat)
private def w71 := 1028956441 :: w70
private theorem r71 : Run s71 w71 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r70 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s72 := next s71 1073733343 5 0 ({33554167} : Finset Nat)
private def w72 := 1073733343 :: w71
private theorem r72 : Run s72 w72 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r71 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s73 := next s72 1604445943 3 0 ({200555743} : Finset Nat)
private def w73 := 1604445943 :: w72
private theorem r73 : Run s73 w73 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r72 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s74 := next s73 2057912881 1 0 ({1028956441} : Finset Nat)
private def w74 := 2057912881 :: w73
private theorem r74 : Run s74 w74 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r73 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s75 := next s74 2147477503 11 0 ({1048573} : Finset Nat)
private def w75 := 2147477503 :: w74
private theorem r75 : Run s75 w75 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r74 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s76 := next s75 2147483647 31 0 (∅ : Finset Nat)
private def w76 := 2147483647 :: w75
private theorem r76 : Run s76 w76 :=
  Run.step (k := 31) (j := 0) (U := ∅) r75 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s77 := next s76 4115825761 1 0 ({2057912881} : Finset Nat)
private def w77 := 4115825761 :: w76
private theorem r77 : Run s77 w77 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r76 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s78 := next s13 16381 1 0 ({8191} : Finset Nat)
private def w78 := 16381 :: w13
private theorem r78 : Run s78 w78 :=
  Run.step (k := 1) (j := 0) (U := {8191}) r13 p16381 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s79 := next s78 131071 17 0 (∅ : Finset Nat)
private def w79 := 131071 :: w78
private theorem r79 : Run s79 w79 :=
  Run.step (k := 17) (j := 0) (U := ∅) r78 p131071 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s80 := next s79 154591 5 0 ({4831} : Finset Nat)
private def w80 := 154591 :: w79
private theorem r80 : Run s80 w80 :=
  Run.step (k := 5) (j := 0) (U := {4831}) r79 p154591 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s81 := next s80 391711 5 0 ({12241} : Finset Nat)
private def w81 := 391711 :: w80
private theorem r81 : Run s81 w81 :=
  Run.step (k := 5) (j := 0) (U := {12241}) r80 p391711 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s82 := next s81 524287 19 0 (∅ : Finset Nat)
private def w82 := 524287 :: w81
private theorem r82 : Run s82 w82 :=
  Run.step (k := 19) (j := 0) (U := ∅) r81 p524287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s83 := next s82 783421 1 0 ({391711} : Finset Nat)
private def w83 := 783421 :: w82
private theorem r83 : Run s83 w83 :=
  Run.step (k := 1) (j := 0) (U := {391711}) r82 p783421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s84 := next s83 1048573 1 0 ({524287} : Finset Nat)
private def w84 := 1048573 :: w83
private theorem r84 : Run s84 w84 :=
  Run.step (k := 1) (j := 0) (U := {524287}) r83 p1048573 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s85 := next s84 1236727 3 0 ({154591} : Finset Nat)
private def w85 := 1236727 :: w84
private theorem r85 : Run s85 w85 :=
  Run.step (k := 3) (j := 0) (U := {154591}) r84 p1236727 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s86 := next s85 1397761 1 0 ({5503,127} : Finset Nat)
private def w86 := 1397761 :: w85
private theorem r86 : Run s86 w86 :=
  Run.step (k := 1) (j := 0) (U := {5503,127}) r85 p1397761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s87 := next s86 2473453 1 0 ({1236727} : Finset Nat)
private def w87 := 2473453 :: w86
private theorem r87 : Run s87 w87 :=
  Run.step (k := 1) (j := 0) (U := {1236727}) r86 p2473453 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s88 := next s87 2795521 1 0 ({1397761} : Finset Nat)
private def w88 := 2795521 :: w87
private theorem r88 : Run s88 w88 :=
  Run.step (k := 1) (j := 0) (U := {1397761}) r87 p2795521 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s89 := next s88 4194271 5 0 ({131071} : Finset Nat)
private def w89 := 4194271 :: w88
private theorem r89 : Run s89 w89 :=
  Run.step (k := 5) (j := 0) (U := {131071}) r88 p4194271 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s90 := next s89 5591041 1 0 ({2795521} : Finset Nat)
private def w90 := 5591041 :: w89
private theorem r90 : Run s90 w90 :=
  Run.step (k := 1) (j := 0) (U := {2795521}) r89 p5591041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s91 := next s90 6152191 13 0 ({751} : Finset Nat)
private def w91 := 6152191 :: w90
private theorem r91 : Run s91 w91 :=
  Run.step (k := 13) (j := 0) (U := {751}) r90 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s92 := next s91 6267367 3 0 ({783421} : Finset Nat)
private def w92 := 6267367 :: w91
private theorem r92 : Run s92 w92 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r91 p6267367 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s93 := next s92 7995391 17 0 ({61} : Finset Nat)
private def w93 := 7995391 :: w92
private theorem r93 : Run s93 w93 :=
  Run.step (k := 17) (j := 0) (U := {61}) r92 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s94 := next s93 33548287 11 0 ({16381} : Finset Nat)
private def w94 := 33548287 :: w93
private theorem r94 : Run s94 w94 :=
  Run.step (k := 11) (j := 0) (U := {16381}) r93 p33548287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s95 := next s94 33554167 3 0 ({4194271} : Finset Nat)
private def w95 := 33554167 :: w94
private theorem r95 : Run s95 w95 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r94 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s96 := next s95 49217527 3 0 ({6152191} : Finset Nat)
private def w96 := 49217527 :: w95
private theorem r96 : Run s96 w96 :=
  Run.step (k := 3) (j := 0) (U := {6152191}) r95 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s97 := next s96 98435053 1 0 ({49217527} : Finset Nat)
private def w97 := 98435053 :: w96
private theorem r97 : Run s97 w97 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r96 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s98 := next s97 200555743 5 0 ({6267367} : Finset Nat)
private def w98 := 200555743 :: w97
private theorem r98 : Run s98 w98 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r97 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s99 := next s98 255852511 5 0 ({7995391} : Finset Nat)
private def w99 := 255852511 :: w98
private theorem r99 : Run s99 w99 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r98 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s100 := next s99 257239111 3 0 ({2473453,13} : Finset Nat)
private def w100 := 257239111 :: w99
private theorem r100 : Run s100 w100 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r99 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s101 := next s100 511705021 1 0 ({255852511} : Finset Nat)
private def w101 := 511705021 :: w100
private theorem r101 : Run s101 w101 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r100 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s102 := next s101 514478221 1 0 ({257239111} : Finset Nat)
private def w102 := 514478221 :: w101
private theorem r102 : Run s102 w102 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r101 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s103 := next s102 1023410041 1 0 ({511705021} : Finset Nat)
private def w103 := 1023410041 :: w102
private theorem r103 : Run s103 w103 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r102 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s104 := next s103 1028956441 1 0 ({514478221} : Finset Nat)
private def w104 := 1028956441 :: w103
private theorem r104 : Run s104 w104 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r103 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s105 := next s104 1073733343 5 0 ({33554167} : Finset Nat)
private def w105 := 1073733343 :: w104
private theorem r105 : Run s105 w105 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r104 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s106 := next s105 1604445943 3 0 ({200555743} : Finset Nat)
private def w106 := 1604445943 :: w105
private theorem r106 : Run s106 w106 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r105 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s107 := next s106 2057912881 1 0 ({1028956441} : Finset Nat)
private def w107 := 2057912881 :: w106
private theorem r107 : Run s107 w107 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r106 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s108 := next s107 2147477503 11 0 ({1048573} : Finset Nat)
private def w108 := 2147477503 :: w107
private theorem r108 : Run s108 w108 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r107 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s109 := next s108 2147483647 31 0 (∅ : Finset Nat)
private def w109 := 2147483647 :: w108
private theorem r109 : Run s109 w109 :=
  Run.step (k := 31) (j := 0) (U := ∅) r108 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s110 := next s109 4115825761 1 0 ({2057912881} : Finset Nat)
private def w110 := 4115825761 :: w109
private theorem r110 : Run s110 w110 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r109 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s111 := next s26 6152191 13 0 ({751} : Finset Nat)
private def w111 := 6152191 :: w26
private theorem r111 : Run s111 w111 :=
  Run.step (k := 13) (j := 0) (U := {751}) r26 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s112 := next s111 6267367 3 0 ({783421} : Finset Nat)
private def w112 := 6267367 :: w111
private theorem r112 : Run s112 w112 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r111 p6267367 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s113 := next s112 7995391 17 0 ({61} : Finset Nat)
private def w113 := 7995391 :: w112
private theorem r113 : Run s113 w113 :=
  Run.step (k := 17) (j := 0) (U := {61}) r112 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s114 := next s113 33554167 3 0 ({4194271} : Finset Nat)
private def w114 := 33554167 :: w113
private theorem r114 : Run s114 w114 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r113 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s115 := next s114 49217527 3 0 ({6152191} : Finset Nat)
private def w115 := 49217527 :: w114
private theorem r115 : Run s115 w115 :=
  Run.step (k := 3) (j := 0) (U := {6152191}) r114 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s116 := next s115 89456671 5 0 ({2795521} : Finset Nat)
private def w116 := 89456671 :: w115
private theorem r116 : Run s116 w116 :=
  Run.step (k := 5) (j := 0) (U := {2795521}) r115 p89456671 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s117 := next s116 98435053 1 0 ({49217527} : Finset Nat)
private def w117 := 98435053 :: w116
private theorem r117 : Run s117 w117 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r116 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s118 := next s117 200555743 5 0 ({6267367} : Finset Nat)
private def w118 := 200555743 :: w117
private theorem r118 : Run s118 w118 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r117 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s119 := next s118 255852511 5 0 ({7995391} : Finset Nat)
private def w119 := 255852511 :: w118
private theorem r119 : Run s119 w119 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r118 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s120 := next s119 257239111 3 0 ({2473453,13} : Finset Nat)
private def w120 := 257239111 :: w119
private theorem r120 : Run s120 w120 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r119 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s121 := next s120 511705021 1 0 ({255852511} : Finset Nat)
private def w121 := 511705021 :: w120
private theorem r121 : Run s121 w121 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r120 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s122 := next s121 514478221 1 0 ({257239111} : Finset Nat)
private def w122 := 514478221 :: w121
private theorem r122 : Run s122 w122 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r121 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s123 := next s122 1023410041 1 0 ({511705021} : Finset Nat)
private def w123 := 1023410041 :: w122
private theorem r123 : Run s123 w123 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r122 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s124 := next s123 1028956441 1 0 ({514478221} : Finset Nat)
private def w124 := 1028956441 :: w123
private theorem r124 : Run s124 w124 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r123 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s125 := next s124 1073733343 5 0 ({33554167} : Finset Nat)
private def w125 := 1073733343 :: w124
private theorem r125 : Run s125 w125 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r124 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s126 := next s125 1604445943 3 0 ({200555743} : Finset Nat)
private def w126 := 1604445943 :: w125
private theorem r126 : Run s126 w126 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r125 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s127 := next s126 2057912881 1 0 ({1028956441} : Finset Nat)
private def w127 := 2057912881 :: w126
private theorem r127 : Run s127 w127 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r126 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s128 := next s127 2147477503 11 0 ({1048573} : Finset Nat)
private def w128 := 2147477503 :: w127
private theorem r128 : Run s128 w128 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r127 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s129 := next s128 2147483647 31 0 (∅ : Finset Nat)
private def w129 := 2147483647 :: w128
private theorem r129 : Run s129 w129 :=
  Run.step (k := 31) (j := 0) (U := ∅) r128 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s130 := next s129 4115825761 1 0 ({2057912881} : Finset Nat)
private def w130 := 4115825761 :: w129
private theorem r130 : Run s130 w130 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r129 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s131 := next s57 6152191 13 0 ({751} : Finset Nat)
private def w131 := 6152191 :: w57
private theorem r131 : Run s131 w131 :=
  Run.step (k := 13) (j := 0) (U := {751}) r57 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s132 := next s131 6267367 3 0 ({783421} : Finset Nat)
private def w132 := 6267367 :: w131
private theorem r132 : Run s132 w132 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r131 p6267367 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s133 := next s132 7995391 17 0 ({61} : Finset Nat)
private def w133 := 7995391 :: w132
private theorem r133 : Run s133 w133 :=
  Run.step (k := 17) (j := 0) (U := {61}) r132 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s134 := next s133 33554167 3 0 ({4194271} : Finset Nat)
private def w134 := 33554167 :: w133
private theorem r134 : Run s134 w134 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r133 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s135 := next s134 49217527 3 0 ({6152191} : Finset Nat)
private def w135 := 49217527 :: w134
private theorem r135 : Run s135 w135 :=
  Run.step (k := 3) (j := 0) (U := {6152191}) r134 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s136 := next s135 89456671 5 0 ({2795521} : Finset Nat)
private def w136 := 89456671 :: w135
private theorem r136 : Run s136 w136 :=
  Run.step (k := 5) (j := 0) (U := {2795521}) r135 p89456671 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s137 := next s136 98435053 1 0 ({49217527} : Finset Nat)
private def w137 := 98435053 :: w136
private theorem r137 : Run s137 w137 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r136 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s138 := next s137 200555743 5 0 ({6267367} : Finset Nat)
private def w138 := 200555743 :: w137
private theorem r138 : Run s138 w138 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r137 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s139 := next s138 255852511 5 0 ({7995391} : Finset Nat)
private def w139 := 255852511 :: w138
private theorem r139 : Run s139 w139 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r138 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s140 := next s139 257239111 3 0 ({2473453,13} : Finset Nat)
private def w140 := 257239111 :: w139
private theorem r140 : Run s140 w140 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r139 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s141 := next s140 511705021 1 0 ({255852511} : Finset Nat)
private def w141 := 511705021 :: w140
private theorem r141 : Run s141 w141 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r140 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s142 := next s141 514478221 1 0 ({257239111} : Finset Nat)
private def w142 := 514478221 :: w141
private theorem r142 : Run s142 w142 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r141 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s143 := next s142 1023410041 1 0 ({511705021} : Finset Nat)
private def w143 := 1023410041 :: w142
private theorem r143 : Run s143 w143 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r142 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s144 := next s143 1028956441 1 0 ({514478221} : Finset Nat)
private def w144 := 1028956441 :: w143
private theorem r144 : Run s144 w144 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r143 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s145 := next s144 1073733343 5 0 ({33554167} : Finset Nat)
private def w145 := 1073733343 :: w144
private theorem r145 : Run s145 w145 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r144 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s146 := next s145 1604445943 3 0 ({200555743} : Finset Nat)
private def w146 := 1604445943 :: w145
private theorem r146 : Run s146 w146 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r145 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s147 := next s146 2057912881 1 0 ({1028956441} : Finset Nat)
private def w147 := 2057912881 :: w146
private theorem r147 : Run s147 w147 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r146 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s148 := next s147 2147477503 11 0 ({1048573} : Finset Nat)
private def w148 := 2147477503 :: w147
private theorem r148 : Run s148 w148 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r147 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s149 := next s148 2147483647 31 0 (∅ : Finset Nat)
private def w149 := 2147483647 :: w148
private theorem r149 : Run s149 w149 :=
  Run.step (k := 31) (j := 0) (U := ∅) r148 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s150 := next s149 4115825761 1 0 ({2057912881} : Finset Nat)
private def w150 := 4115825761 :: w149
private theorem r150 : Run s150 w150 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r149 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s151 := next s89 6152191 13 0 ({751} : Finset Nat)
private def w151 := 6152191 :: w89
private theorem r151 : Run s151 w151 :=
  Run.step (k := 13) (j := 0) (U := {751}) r89 p6152191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s152 := next s151 6267367 3 0 ({783421} : Finset Nat)
private def w152 := 6267367 :: w151
private theorem r152 : Run s152 w152 :=
  Run.step (k := 3) (j := 0) (U := {783421}) r151 p6267367 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s153 := next s152 7995391 17 0 ({61} : Finset Nat)
private def w153 := 7995391 :: w152
private theorem r153 : Run s153 w153 :=
  Run.step (k := 17) (j := 0) (U := {61}) r152 p7995391 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s154 := next s153 33548287 11 0 ({16381} : Finset Nat)
private def w154 := 33548287 :: w153
private theorem r154 : Run s154 w154 :=
  Run.step (k := 11) (j := 0) (U := {16381}) r153 p33548287 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s155 := next s154 33554167 3 0 ({4194271} : Finset Nat)
private def w155 := 33554167 :: w154
private theorem r155 : Run s155 w155 :=
  Run.step (k := 3) (j := 0) (U := {4194271}) r154 p33554167 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s156 := next s155 49217527 3 0 ({6152191} : Finset Nat)
private def w156 := 49217527 :: w155
private theorem r156 : Run s156 w156 :=
  Run.step (k := 3) (j := 0) (U := {6152191}) r155 p49217527 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s157 := next s156 89456671 5 0 ({2795521} : Finset Nat)
private def w157 := 89456671 :: w156
private theorem r157 : Run s157 w157 :=
  Run.step (k := 5) (j := 0) (U := {2795521}) r156 p89456671 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s158 := next s157 98435053 1 0 ({49217527} : Finset Nat)
private def w158 := 98435053 :: w157
private theorem r158 : Run s158 w158 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r157 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s159 := next s158 200555743 5 0 ({6267367} : Finset Nat)
private def w159 := 200555743 :: w158
private theorem r159 : Run s159 w159 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r158 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s160 := next s159 255852511 5 0 ({7995391} : Finset Nat)
private def w160 := 255852511 :: w159
private theorem r160 : Run s160 w160 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r159 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s161 := next s160 257239111 3 0 ({2473453,13} : Finset Nat)
private def w161 := 257239111 :: w160
private theorem r161 : Run s161 w161 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r160 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s162 := next s161 511705021 1 0 ({255852511} : Finset Nat)
private def w162 := 511705021 :: w161
private theorem r162 : Run s162 w162 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r161 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s163 := next s162 514478221 1 0 ({257239111} : Finset Nat)
private def w163 := 514478221 :: w162
private theorem r163 : Run s163 w163 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r162 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s164 := next s163 1023410041 1 0 ({511705021} : Finset Nat)
private def w164 := 1023410041 :: w163
private theorem r164 : Run s164 w164 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r163 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s165 := next s164 1028956441 1 0 ({514478221} : Finset Nat)
private def w165 := 1028956441 :: w164
private theorem r165 : Run s165 w165 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r164 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s166 := next s165 1073733343 5 0 ({33554167} : Finset Nat)
private def w166 := 1073733343 :: w165
private theorem r166 : Run s166 w166 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r165 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s167 := next s166 1604445943 3 0 ({200555743} : Finset Nat)
private def w167 := 1604445943 :: w166
private theorem r167 : Run s167 w167 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r166 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s168 := next s167 2057912881 1 0 ({1028956441} : Finset Nat)
private def w168 := 2057912881 :: w167
private theorem r168 : Run s168 w168 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r167 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s169 := next s168 2147477503 11 0 ({1048573} : Finset Nat)
private def w169 := 2147477503 :: w168
private theorem r169 : Run s169 w169 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r168 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s170 := next s169 2147483647 31 0 (∅ : Finset Nat)
private def w170 := 2147483647 :: w169
private theorem r170 : Run s170 w170 :=
  Run.step (k := 31) (j := 0) (U := ∅) r169 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s171 := next s170 4115825761 1 0 ({2057912881} : Finset Nat)
private def w171 := 4115825761 :: w170
private theorem r171 : Run s171 w171 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r170 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s172 := next s115 98435053 1 0 ({49217527} : Finset Nat)
private def w172 := 98435053 :: w115
private theorem r172 : Run s172 w172 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r115 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s173 := next s172 200555743 5 0 ({6267367} : Finset Nat)
private def w173 := 200555743 :: w172
private theorem r173 : Run s173 w173 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r172 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s174 := next s173 255852511 5 0 ({7995391} : Finset Nat)
private def w174 := 255852511 :: w173
private theorem r174 : Run s174 w174 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r173 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s175 := next s174 257239111 3 0 ({2473453,13} : Finset Nat)
private def w175 := 257239111 :: w174
private theorem r175 : Run s175 w175 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r174 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s176 := next s175 357826687 7 0 ({2795521} : Finset Nat)
private def w176 := 357826687 :: w175
private theorem r176 : Run s176 w176 :=
  Run.step (k := 7) (j := 0) (U := {2795521}) r175 p357826687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s177 := next s176 511705021 1 0 ({255852511} : Finset Nat)
private def w177 := 511705021 :: w176
private theorem r177 : Run s177 w177 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r176 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s178 := next s177 514478221 1 0 ({257239111} : Finset Nat)
private def w178 := 514478221 :: w177
private theorem r178 : Run s178 w178 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r177 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s179 := next s178 1023410041 1 0 ({511705021} : Finset Nat)
private def w179 := 1023410041 :: w178
private theorem r179 : Run s179 w179 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r178 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s180 := next s179 1028956441 1 0 ({514478221} : Finset Nat)
private def w180 := 1028956441 :: w179
private theorem r180 : Run s180 w180 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r179 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s181 := next s180 1073733343 5 0 ({33554167} : Finset Nat)
private def w181 := 1073733343 :: w180
private theorem r181 : Run s181 w181 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r180 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s182 := next s181 1604445943 3 0 ({200555743} : Finset Nat)
private def w182 := 1604445943 :: w181
private theorem r182 : Run s182 w182 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r181 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s183 := next s182 2057912881 1 0 ({1028956441} : Finset Nat)
private def w183 := 2057912881 :: w182
private theorem r183 : Run s183 w183 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r182 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s184 := next s183 2147477503 11 0 ({1048573} : Finset Nat)
private def w184 := 2147477503 :: w183
private theorem r184 : Run s184 w184 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r183 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s185 := next s184 2147483647 31 0 (∅ : Finset Nat)
private def w185 := 2147483647 :: w184
private theorem r185 : Run s185 w185 :=
  Run.step (k := 31) (j := 0) (U := ∅) r184 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s186 := next s185 4115825761 1 0 ({2057912881} : Finset Nat)
private def w186 := 4115825761 :: w185
private theorem r186 : Run s186 w186 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r185 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s187 := next s135 98435053 1 0 ({49217527} : Finset Nat)
private def w187 := 98435053 :: w135
private theorem r187 : Run s187 w187 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r135 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s188 := next s187 200555743 5 0 ({6267367} : Finset Nat)
private def w188 := 200555743 :: w187
private theorem r188 : Run s188 w188 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r187 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s189 := next s188 255852511 5 0 ({7995391} : Finset Nat)
private def w189 := 255852511 :: w188
private theorem r189 : Run s189 w189 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r188 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s190 := next s189 257239111 3 0 ({2473453,13} : Finset Nat)
private def w190 := 257239111 :: w189
private theorem r190 : Run s190 w190 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r189 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s191 := next s190 357826687 7 0 ({2795521} : Finset Nat)
private def w191 := 357826687 :: w190
private theorem r191 : Run s191 w191 :=
  Run.step (k := 7) (j := 0) (U := {2795521}) r190 p357826687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s192 := next s191 511705021 1 0 ({255852511} : Finset Nat)
private def w192 := 511705021 :: w191
private theorem r192 : Run s192 w192 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r191 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s193 := next s192 514478221 1 0 ({257239111} : Finset Nat)
private def w193 := 514478221 :: w192
private theorem r193 : Run s193 w193 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r192 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s194 := next s193 1023410041 1 0 ({511705021} : Finset Nat)
private def w194 := 1023410041 :: w193
private theorem r194 : Run s194 w194 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r193 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s195 := next s194 1028956441 1 0 ({514478221} : Finset Nat)
private def w195 := 1028956441 :: w194
private theorem r195 : Run s195 w195 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r194 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s196 := next s195 1073733343 5 0 ({33554167} : Finset Nat)
private def w196 := 1073733343 :: w195
private theorem r196 : Run s196 w196 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r195 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s197 := next s196 1604445943 3 0 ({200555743} : Finset Nat)
private def w197 := 1604445943 :: w196
private theorem r197 : Run s197 w197 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r196 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s198 := next s197 2057912881 1 0 ({1028956441} : Finset Nat)
private def w198 := 2057912881 :: w197
private theorem r198 : Run s198 w198 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r197 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s199 := next s198 2147477503 11 0 ({1048573} : Finset Nat)
private def w199 := 2147477503 :: w198
private theorem r199 : Run s199 w199 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r198 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s200 := next s199 2147483647 31 0 (∅ : Finset Nat)
private def w200 := 2147483647 :: w199
private theorem r200 : Run s200 w200 :=
  Run.step (k := 31) (j := 0) (U := ∅) r199 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s201 := next s200 4115825761 1 0 ({2057912881} : Finset Nat)
private def w201 := 4115825761 :: w200
private theorem r201 : Run s201 w201 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r200 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s202 := next s156 98435053 1 0 ({49217527} : Finset Nat)
private def w202 := 98435053 :: w156
private theorem r202 : Run s202 w202 :=
  Run.step (k := 1) (j := 0) (U := {49217527}) r156 p98435053 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s203 := next s202 200555743 5 0 ({6267367} : Finset Nat)
private def w203 := 200555743 :: w202
private theorem r203 : Run s203 w203 :=
  Run.step (k := 5) (j := 0) (U := {6267367}) r202 p200555743 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s204 := next s203 255852511 5 0 ({7995391} : Finset Nat)
private def w204 := 255852511 :: w203
private theorem r204 : Run s204 w204 :=
  Run.step (k := 5) (j := 0) (U := {7995391}) r203 p255852511 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s205 := next s204 257239111 3 0 ({2473453,13} : Finset Nat)
private def w205 := 257239111 :: w204
private theorem r205 : Run s205 w205 :=
  Run.step (k := 3) (j := 0) (U := {2473453,13}) r204 p257239111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s206 := next s205 357826687 7 0 ({2795521} : Finset Nat)
private def w206 := 357826687 :: w205
private theorem r206 : Run s206 w206 :=
  Run.step (k := 7) (j := 0) (U := {2795521}) r205 p357826687 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s207 := next s206 511705021 1 0 ({255852511} : Finset Nat)
private def w207 := 511705021 :: w206
private theorem r207 : Run s207 w207 :=
  Run.step (k := 1) (j := 0) (U := {255852511}) r206 p511705021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s208 := next s207 514478221 1 0 ({257239111} : Finset Nat)
private def w208 := 514478221 :: w207
private theorem r208 : Run s208 w208 :=
  Run.step (k := 1) (j := 0) (U := {257239111}) r207 p514478221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s209 := next s208 1023410041 1 0 ({511705021} : Finset Nat)
private def w209 := 1023410041 :: w208
private theorem r209 : Run s209 w209 :=
  Run.step (k := 1) (j := 0) (U := {511705021}) r208 p1023410041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s210 := next s209 1028956441 1 0 ({514478221} : Finset Nat)
private def w210 := 1028956441 :: w209
private theorem r210 : Run s210 w210 :=
  Run.step (k := 1) (j := 0) (U := {514478221}) r209 p1028956441 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s211 := next s210 1073733343 5 0 ({33554167} : Finset Nat)
private def w211 := 1073733343 :: w210
private theorem r211 : Run s211 w211 :=
  Run.step (k := 5) (j := 0) (U := {33554167}) r210 p1073733343 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s212 := next s211 1604445943 3 0 ({200555743} : Finset Nat)
private def w212 := 1604445943 :: w211
private theorem r212 : Run s212 w212 :=
  Run.step (k := 3) (j := 0) (U := {200555743}) r211 p1604445943 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s213 := next s212 2057912881 1 0 ({1028956441} : Finset Nat)
private def w213 := 2057912881 :: w212
private theorem r213 : Run s213 w213 :=
  Run.step (k := 1) (j := 0) (U := {1028956441}) r212 p2057912881 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s214 := next s213 2147477503 11 0 ({1048573} : Finset Nat)
private def w214 := 2147477503 :: w213
private theorem r214 : Run s214 w214 :=
  Run.step (k := 11) (j := 0) (U := {1048573}) r213 p2147477503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s215 := next s214 2147483647 31 0 (∅ : Finset Nat)
private def w215 := 2147483647 :: w214
private theorem r215 : Run s215 w215 :=
  Run.step (k := 31) (j := 0) (U := ∅) r214 p2147483647 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s216 := next s215 4115825761 1 0 ({2057912881} : Finset Nat)
private def w216 := 4115825761 :: w215
private theorem r216 : Run s216 w216 :=
  Run.step (k := 1) (j := 0) (U := {2057912881}) r215 p4115825761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Coordinates of the common registered prime-383 prefix of all nine words. -/
theorem registered383_coordinates :
    let s := evaluate [383,151,127,61,47]
    s.remaining = 41 ∧ s.floor = 383 ∧ s.threes = 0 ∧ s.scale = 2^46 ∧
      s.support = ({13,43,47,61,127,151,383} : Finset Nat) := by
  have state : evaluate [383,151,127,61,47] = s5 := r5.evaluates
  dsimp only
  rw [state]
  decide +kernel

def words : List (List Nat) := [w46,w77,w110,w130,w150,w171,w186,w201,w216]

def FullHistory (ps : List Nat) : Prop :=
  ∃ s : Position, Run s ps ∧ NonterminalPrefixes s ps ∧ ps.length = 46 ∧
    s.remaining = 0 ∧ s.threes = 0 ∧ s.floor = 4115825761 ∧
    s.scale < twiceK s.threes s.support

theorem nine_distinct : words.length = 9 ∧ words.Nodup := by decide +kernel

theorem histories (ps : List Nat) (member : ps ∈ words) : FullHistory ps := by
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have strict : s46.scale < twiceK s46.threes s46.support := by decide +kernel
    exact ⟨s46, r46, nonterminal_of_endpoint r46 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s77.scale < twiceK s77.threes s77.support := by decide +kernel
    exact ⟨s77, r77, nonterminal_of_endpoint r77 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s110.scale < twiceK s110.threes s110.support := by decide +kernel
    exact ⟨s110, r110, nonterminal_of_endpoint r110 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s130.scale < twiceK s130.threes s130.support := by decide +kernel
    exact ⟨s130, r130, nonterminal_of_endpoint r130 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s150.scale < twiceK s150.threes s150.support := by decide +kernel
    exact ⟨s150, r150, nonterminal_of_endpoint r150 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s171.scale < twiceK s171.threes s171.support := by decide +kernel
    exact ⟨s171, r171, nonterminal_of_endpoint r171 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s186.scale < twiceK s186.threes s186.support := by decide +kernel
    exact ⟨s186, r186, nonterminal_of_endpoint r186 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s201.scale < twiceK s201.threes s201.support := by decide +kernel
    exact ⟨s201, r201, nonterminal_of_endpoint r201 strict, rfl, rfl, rfl, rfl, strict⟩
  · have strict : s216.scale < twiceK s216.threes s216.support := by decide +kernel
    exact ⟨s216, r216, nonterminal_of_endpoint r216 strict, rfl, rfl, rfl, rfl, strict⟩

theorem registered_cuts
    (registered : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2)
    {ps : List Nat} (member : ps ∈ words) : Within PricedCut ps := by
  obtain ⟨s,_,history,_,zero,_,_,_⟩ := histories ps member
  apply registered_cutoff_of_history history zero _ registered
  have verified : words.all (fun w => w.all (fun p => decide (1 ≤ twos (p+1) ∧
      2^(twos (p+1)) ≤ p+1 ∧ p ∉ ({23,137,547} : Finset ℕ)))) = true := by decide +kernel
  have valid := List.all_eq_true.mp verified ps member
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp valid p hp)

#print axioms nine_distinct
#print axioms histories
#print axioms registered_cuts
end MathFleet.W406.FullFuel.Sharp

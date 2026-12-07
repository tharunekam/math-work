import MathFleet.W406.LucasArithmetic.PrimalityAPI
import TerminalFixedPoints

/-!
# Consecutive indexed primes at the A247824 forward crossings

The Lucas arithmetic interface is from the W406 complete-divisor certificate,
commit 19665dcf7712e0d314cee6fb7d2757c156eddb8b. Each repeated factor of
p − 1 is listed with its multiplicity. The small divisor lists certify the
entire adjacent prime gap independently of the rank certificate.
-/

namespace W854.EndpointPrimes
open MathFleet.W406.PrimeCertificates

private theorem p2 : Nat.Prime 2 := Nat.prime_two

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p3 : Nat.Prime 3 :=
  certify_of_checks 3 2 [2]
    ⟨p2, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p5 : Nat.Prime 5 :=
  certify_of_checks 5 2 [2, 2]
    ⟨p2, p2, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p7 : Nat.Prime 7 :=
  certify_of_checks 7 3 [2, 3]
    ⟨p2, p3, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p11 : Nat.Prime 11 :=
  certify_of_checks 11 2 [2, 5]
    ⟨p2, p5, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p17 : Nat.Prime 17 :=
  certify_of_checks 17 3 [2, 2, 2, 2]
    ⟨p2, p2, p2, p2, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p19 : Nat.Prime 19 :=
  certify_of_checks 19 2 [2, 3, 3]
    ⟨p2, p3, p3, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p23 : Nat.Prime 23 :=
  certify_of_checks 23 5 [2, 11]
    ⟨p2, p11, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p29 : Nat.Prime 29 :=
  certify_of_checks 29 2 [2, 2, 7]
    ⟨p2, p2, p7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p37 : Nat.Prime 37 :=
  certify_of_checks 37 2 [2, 2, 3, 3]
    ⟨p2, p2, p3, p3, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p43 : Nat.Prime 43 :=
  certify_of_checks 43 3 [2, 3, 7]
    ⟨p2, p3, p7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p47 : Nat.Prime 47 :=
  certify_of_checks 47 5 [2, 23]
    ⟨p2, p23, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p59 : Nat.Prime 59 :=
  certify_of_checks 59 2 [2, 29]
    ⟨p2, p29, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p71 : Nat.Prime 71 :=
  certify_of_checks 71 7 [2, 5, 7]
    ⟨p2, p5, p7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p89 : Nat.Prime 89 :=
  certify_of_checks 89 3 [2, 2, 2, 11]
    ⟨p2, p2, p2, p11, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p97 : Nat.Prime 97 :=
  certify_of_checks 97 5 [2, 2, 2, 2, 2, 3]
    ⟨p2, p2, p2, p2, p2, p3, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p103 : Nat.Prime 103 :=
  certify_of_checks 103 5 [2, 3, 17]
    ⟨p2, p3, p17, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p149 : Nat.Prime 149 :=
  certify_of_checks 149 2 [2, 2, 37]
    ⟨p2, p2, p37, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p173 : Nat.Prime 173 :=
  certify_of_checks 173 2 [2, 2, 43]
    ⟨p2, p2, p43, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p179 : Nat.Prime 179 :=
  certify_of_checks 179 2 [2, 89]
    ⟨p2, p89, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p347 : Nat.Prime 347 :=
  certify_of_checks 347 2 [2, 173]
    ⟨p2, p173, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p359 : Nat.Prime 359 :=
  certify_of_checks 359 7 [2, 179]
    ⟨p2, p179, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p389 : Nat.Prime 389 :=
  certify_of_checks 389 2 [2, 2, 97]
    ⟨p2, p2, p97, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p419 : Nat.Prime 419 :=
  certify_of_checks 419 2 [2, 11, 19]
    ⟨p2, p11, p19, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p701 : Nat.Prime 701 :=
  certify_of_checks 701 2 [2, 2, 5, 5, 7]
    ⟨p2, p2, p5, p5, p7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p839 : Nat.Prime 839 :=
  certify_of_checks 839 11 [2, 419]
    ⟨p2, p419, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p883 : Nat.Prime 883 :=
  certify_of_checks 883 2 [2, 3, 3, 7, 7]
    ⟨p2, p3, p3, p7, p7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p21313 : Nat.Prime 21313 :=
  certify_of_checks 21313 5 [2, 2, 2, 2, 2, 2, 3, 3, 37]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p37, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p101957 : Nat.Prime 101957 :=
  certify_of_checks 101957 2 [2, 2, 71, 359]
    ⟨p2, p2, p71, p359, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p171161 : Nat.Prime 171161 :=
  certify_of_checks 171161 6 [2, 2, 2, 5, 11, 389]
    ⟨p2, p2, p2, p5, p11, p389, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p255757 : Nat.Prime 255757 :=
  certify_of_checks 255757 5 [2, 2, 3, 21313]
    ⟨p2, p2, p3, p21313, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p2093041 : Nat.Prime 2093041 :=
  certify_of_checks 2093041 13 [2, 2, 2, 2, 3, 3, 3, 3, 5, 17, 19]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p5, p17, p19, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p2732581 : Nat.Prime 2732581 :=
  certify_of_checks 2732581 2 [2, 2, 3, 3, 5, 17, 19, 47]
    ⟨p2, p2, p3, p3, p5, p17, p19, p47, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p7919053 : Nat.Prime 7919053 :=
  certify_of_checks 7919053 2 [2, 2, 3, 43, 103, 149]
    ⟨p2, p2, p3, p43, p103, p149, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p30179273 : Nat.Prime 30179273 :=
  certify_of_checks 30179273 3 [2, 2, 2, 37, 101957]
    ⟨p2, p2, p2, p37, p101957, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p30179327 : Nat.Prime 30179327 :=
  certify_of_checks 30179327 5 [2, 59, 255757]
    ⟨p2, p59, p255757, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p94085417 : Nat.Prime 94085417 :=
  certify_of_checks 94085417 3 [2, 2, 2, 19, 701, 883]
    ⟨p2, p2, p2, p19, p701, p883, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p94085461 : Nat.Prime 94085461 :=
  certify_of_checks 94085461 2 [2, 2, 3, 3, 5, 7, 89, 839]
    ⟨p2, p2, p3, p3, p5, p7, p89, p839, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p237571469 : Nat.Prime 237571469 :=
  certify_of_checks 237571469 2 [2, 2, 347, 171161]
    ⟨p2, p2, p347, p171161, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p237571591 : Nat.Prime 237571591 :=
  certify_of_checks 237571591 6 [2, 3, 5, 7919053]
    ⟨p2, p3, p5, p7919053, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p590237497 : Nat.Prime 590237497 :=
  certify_of_checks 590237497 5 [2, 2, 2, 3, 3, 3, 2732581]
    ⟨p2, p2, p2, p3, p3, p3, p2732581, trivial⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p590237563 : Nat.Prime 590237563 :=
  certify_of_checks 590237563 3 [2, 3, 47, 2093041]
    ⟨p2, p3, p47, p2093041, trivial⟩ (by decide +kernel)

private theorem indexed {p r : ℕ} (prime : p.Prime) (rank : Nat.primeCounting' p = r) :
    Nat.nth Nat.Prime r = p := by
  rw [← rank]
  exact Nat.nth_count prime

private theorem count_after {p : ℕ} (prime : p.Prime) :
    Nat.primeCounting' (p + 1) = Nat.primeCounting' p + 1 := by
  change Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1
  rw [Nat.count_succ, if_pos prime]

theorem pair16 (rank : Nat.primeCounting' 30179287 = 1868321) :
    Nat.nth Nat.Prime 1868320 = 30179273 ∧ Nat.nth Nat.Prime 1868321 = 30179327 := by
  have below := W854.ExactTerminal.no_new_primes
    (n := 30179274) (ds := [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2]) (by decide +kernel)
  change Nat.primeCounting' 30179287 = Nat.primeCounting' (30179273 + 1) at below
  have above := W854.ExactTerminal.no_new_primes
    (n := 30179287) (ds := [163, 2, 3, 2, 3671, 2, 293, 2, 3, 2, 1301, 2, 1129, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, 47, 2, 3, 2, 5, 2, 7, 2, 3, 2, 41, 2, 61, 2, 3, 2]) (by decide +kernel)
  change Nat.primeCounting' 30179327 = Nat.primeCounting' 30179287 at above
  rw [count_after p30179273, rank] at below
  exact ⟨indexed (r := 1868320) p30179273 (by omega), indexed (r := 1868321) p30179327 (above.trans rank)⟩

theorem pair17 (rank : Nat.primeCounting' 94085425 = 5439830) :
    Nat.nth Nat.Prime 5439829 = 94085417 ∧ Nat.nth Nat.Prime 5439830 = 94085461 := by
  have below := W854.ExactTerminal.no_new_primes
    (n := 94085418) (ds := [2, 43, 2, 3, 2, 1889, 2]) (by decide +kernel)
  change Nat.primeCounting' 94085425 = Nat.primeCounting' (94085417 + 1) at below
  have above := W854.ExactTerminal.no_new_primes
    (n := 94085425) (ds := [5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 71, 2, 3, 2, 53, 2, 179, 2, 3, 2, 41, 2, 7351, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2]) (by decide +kernel)
  change Nat.primeCounting' 94085461 = Nat.primeCounting' 94085425 at above
  rw [count_after p94085417, rank] at below
  exact ⟨indexed (r := 5439829) p94085417 (by omega), indexed (r := 5439830) p94085461 (above.trans rank)⟩

theorem pair18 (rank : Nat.primeCounting' 237571549 = 13035616) :
    Nat.nth Nat.Prime 13035615 = 237571469 ∧ Nat.nth Nat.Prime 13035616 = 237571591 := by
  have below := W854.ExactTerminal.no_new_primes
    (n := 237571470) (ds := [2, 151, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 1327, 2, 3, 2, 37, 2, 223, 2, 3, 2, 53, 2, 5, 2, 3, 2, 11, 2, 773, 2, 3, 2, 5, 2, 31, 2, 3, 2, 47, 2, 131, 2, 3, 2, 43, 2, 9721, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 857, 2, 11, 2, 3, 2, 2477, 2]) (by decide +kernel)
  change Nat.primeCounting' 237571549 = Nat.primeCounting' (237571469 + 1) at below
  have above := W854.ExactTerminal.no_new_primes
    (n := 237571549) (ds := [17, 2, 3, 2, 8053, 2, 5, 2, 3, 2, 197, 2, 37, 2, 3, 2, 5, 2, 29, 2, 3, 2, 257, 2, 19, 2, 3, 2, 23, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 41, 2]) (by decide +kernel)
  change Nat.primeCounting' 237571591 = Nat.primeCounting' 237571549 at above
  rw [count_after p237571469, rank] at below
  exact ⟨indexed (r := 13035615) p237571469 (by omega), indexed (r := 13035616) p237571591 (above.trans rank)⟩

theorem pair19 (rank : Nat.primeCounting' 590237533 = 30841310) :
    Nat.nth Nat.Prime 30841309 = 590237497 ∧ Nat.nth Nat.Prime 30841310 = 590237563 := by
  have below := W854.ExactTerminal.no_new_primes
    (n := 590237498) (ds := [2, 3, 2, 7, 2, 9319, 2, 3, 2, 109, 2, 4993, 2, 3, 2, 16937, 2, 5, 2, 3, 2, 79, 2, 53, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2]) (by decide +kernel)
  change Nat.primeCounting' 590237533 = Nat.primeCounting' (590237497 + 1) at below
  have above := W854.ExactTerminal.no_new_primes
    (n := 590237533) (ds := [113, 2, 3, 2, 709, 2, 7307, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 181, 2]) (by decide +kernel)
  change Nat.primeCounting' 590237563 = Nat.primeCounting' 590237533 at above
  rw [count_after p590237497, rank] at below
  exact ⟨indexed (r := 30841309) p590237497 (by omega), indexed (r := 30841310) p590237563 (above.trans rank)⟩

end W854.EndpointPrimes

#print axioms W854.EndpointPrimes.pair16
#print axioms W854.EndpointPrimes.pair17
#print axioms W854.EndpointPrimes.pair18
#print axioms W854.EndpointPrimes.pair19

import Repeated41Tail1913Certificates

namespace Repeated41Tail1913Certificates
open Repeated41Tail1913Lucas
set_option maxHeartbeats 0

theorem cert2 : ByDivisors 2 :=
  certify 2 1 [] (by decide) (by decide) (by rfl) (by rfl) knownNil (by rfl)

theorem cert3 : ByDivisors 3 :=
  certify 3 2 [(2, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 knownNil) (by rfl)

theorem cert5 : ByDivisors 5 :=
  certify 5 2 [(2, 2)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 knownNil) (by rfl)

theorem cert7 : ByDivisors 7 :=
  certify 7 3 [(2, 1), (3, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 knownNil)) (by rfl)

theorem cert11 : ByDivisors 11 :=
  certify 11 2 [(2, 1), (5, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 knownNil)) (by rfl)

theorem cert13 : ByDivisors 13 :=
  certify 13 2 [(2, 2), (3, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 knownNil)) (by rfl)

theorem cert17 : ByDivisors 17 :=
  certify 17 3 [(2, 4)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 knownNil) (by rfl)

theorem cert19 : ByDivisors 19 :=
  certify 19 2 [(2, 1), (3, 2)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 knownNil)) (by rfl)

theorem cert23 : ByDivisors 23 :=
  certify 23 5 [(2, 1), (11, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert11 knownNil)) (by rfl)

theorem cert29 : ByDivisors 29 :=
  certify 29 2 [(2, 2), (7, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert7 knownNil)) (by rfl)

theorem cert31 : ByDivisors 31 :=
  certify 31 3 [(2, 1), (3, 1), (5, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert5 knownNil))) (by rfl)

theorem cert37 : ByDivisors 37 :=
  certify 37 2 [(2, 2), (3, 2)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 knownNil)) (by rfl)

theorem cert41 : ByDivisors 41 :=
  certify 41 6 [(2, 3), (5, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 knownNil)) (by rfl)

theorem cert43 : ByDivisors 43 :=
  certify 43 3 [(2, 1), (3, 1), (7, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert7 knownNil))) (by rfl)

theorem cert47 : ByDivisors 47 :=
  certify 47 5 [(2, 1), (23, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert23 knownNil)) (by rfl)

theorem cert53 : ByDivisors 53 :=
  certify 53 2 [(2, 2), (13, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert13 knownNil)) (by rfl)

theorem cert59 : ByDivisors 59 :=
  certify 59 2 [(2, 1), (29, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert29 knownNil)) (by rfl)

theorem cert67 : ByDivisors 67 :=
  certify 67 2 [(2, 1), (3, 1), (11, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert11 knownNil))) (by rfl)

theorem cert71 : ByDivisors 71 :=
  certify 71 7 [(2, 1), (5, 1), (7, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 (knownCons cert7 knownNil))) (by rfl)

theorem cert73 : ByDivisors 73 :=
  certify 73 5 [(2, 3), (3, 2)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 knownNil)) (by rfl)

end Repeated41Tail1913Certificates

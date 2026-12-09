import Repeated41Tail1913Group2

namespace Repeated41Tail1913Certificates
open Repeated41Tail1913Lucas
set_option maxHeartbeats 0

theorem cert409 : ByDivisors 409 :=
  certify 409 21 [(2, 3), (3, 1), (17, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert17 knownNil))) (by rfl)

theorem cert491 : ByDivisors 491 :=
  certify 491 2 [(2, 1), (5, 1), (7, 2)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 (knownCons cert7 knownNil))) (by rfl)

theorem cert509 : ByDivisors 509 :=
  certify 509 2 [(2, 2), (127, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert127 knownNil)) (by rfl)

theorem cert547 : ByDivisors 547 :=
  certify 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert7 (knownCons cert13 knownNil)))) (by rfl)

theorem cert593 : ByDivisors 593 :=
  certify 593 3 [(2, 4), (37, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert37 knownNil)) (by rfl)

theorem cert761 : ByDivisors 761 :=
  certify 761 6 [(2, 3), (5, 1), (19, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 (knownCons cert19 knownNil))) (by rfl)

theorem cert809 : ByDivisors 809 :=
  certify 809 3 [(2, 3), (101, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert101 knownNil)) (by rfl)

theorem cert953 : ByDivisors 953 :=
  certify 953 3 [(2, 3), (7, 1), (17, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert7 (knownCons cert17 knownNil))) (by rfl)

theorem cert983 : ByDivisors 983 :=
  certify 983 5 [(2, 1), (491, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert491 knownNil)) (by rfl)

theorem cert991 : ByDivisors 991 :=
  certify 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert5 (knownCons cert11 knownNil)))) (by rfl)

theorem cert1019 : ByDivisors 1019 :=
  certify 1019 2 [(2, 1), (509, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert509 knownNil)) (by rfl)

theorem cert1187 : ByDivisors 1187 :=
  certify 1187 2 [(2, 1), (593, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert593 knownNil)) (by rfl)

theorem cert1231 : ByDivisors 1231 :=
  certify 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert5 (knownCons cert41 knownNil)))) (by rfl)

theorem cert1423 : ByDivisors 1423 :=
  certify 1423 3 [(2, 1), (3, 2), (79, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert79 knownNil))) (by rfl)

theorem cert1523 : ByDivisors 1523 :=
  certify 1523 2 [(2, 1), (761, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert761 knownNil)) (by rfl)

theorem cert1531 : ByDivisors 1531 :=
  certify 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert5 (knownCons cert17 knownNil)))) (by rfl)

theorem cert1553 : ByDivisors 1553 :=
  certify 1553 3 [(2, 4), (97, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert97 knownNil)) (by rfl)

theorem cert1571 : ByDivisors 1571 :=
  certify 1571 2 [(2, 1), (5, 1), (157, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 (knownCons cert157 knownNil))) (by rfl)

theorem cert1579 : ByDivisors 1579 :=
  certify 1579 3 [(2, 1), (3, 1), (263, 1)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert3 (knownCons cert263 knownNil))) (by rfl)

theorem cert1601 : ByDivisors 1601 :=
  certify 1601 3 [(2, 6), (5, 2)] (by decide) (by decide) (by rfl) (by rfl) (knownCons cert2 (knownCons cert5 knownNil)) (by rfl)

end Repeated41Tail1913Certificates

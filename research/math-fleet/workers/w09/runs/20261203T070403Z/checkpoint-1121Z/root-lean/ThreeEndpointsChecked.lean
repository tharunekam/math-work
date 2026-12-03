import EndpointBridge
import RootTwo
import ThreeFalling
import ThreeRows5
import ThreeFallingRows6
import ThreeFallingRows7
import ThreeFallingRows8
import ThreeFallingRows9
import ThreeFallingRows10
import ThreeFallingRows11
import ThreeFallingRows12
import ThreeFallingRows13
import ThreeFallingRows14
import ThreeFallingRows15
import ThreeFallingRows16
import ThreeFallingRows17
import ThreeFallingRows18
import ThreeFallingRows19
import ThreeFallingRows20
import ThreeFallingRows21
import ThreeFallingRows22
import ThreeFallingRows23
import ThreeFallingRows24
import ThreeFallingRows25
import ThreeFallingRows26
import ThreeFallingRows27
import ThreeFallingRows28
import ThreeFallingRows29
import ThreeFallingRows30
import ThreeFallingRows31
import ThreeFallingRows32
import ThreeFallingRows33
import ThreeFallingRows34
import ThreeFallingRows35
import ThreeFallingRows36
import ThreeFallingRows37
import ThreeFallingRows38
import ThreeFallingRows39
import ThreeRepresentation5
import ThreeRepresentation6
import ThreeRepresentation7
import ThreeRepresentation8
import ThreeRepresentation9
import ThreeRepresentation10
import ThreeRepresentation11
import ThreeRepresentation12
import ThreeRepresentation13
import ThreeRepresentation14
import ThreeRepresentation15
import ThreeRepresentation16
import ThreeRepresentation17
import ThreeRepresentation18
import ThreeRepresentation19
import ThreeRepresentation20
import ThreeRepresentation21
import ThreeRepresentation22
import ThreeRepresentation23
import ThreeRepresentation24
import ThreeRepresentation25
import ThreeRepresentation26
import ThreeRepresentation27
import ThreeRepresentation28
import ThreeRepresentation29
import ThreeRepresentation30
import ThreeRepresentation31
import ThreeRepresentation32
import ThreeRepresentation33
import ThreeRepresentation34
import ThreeRepresentation35
import ThreeRepresentation36
import ThreeRepresentation37
import ThreeRepresentation38
import ThreeRepresentation39

namespace MO121687.Full
open ThreeData

theorem three_endpoints_checked : ThreeEndpoints := by
  intro n hn hn'
  interval_cases n
  · exact endpoint_of_checks 5 (denominator 5) (weights 5) (by decide) representation_5 check_5
  · exact endpoint_of_checks 6 (denominator 6) (weights 6) (by decide) representation_6 (ThreeFalling.check_implies_original (by decide) falling_6)
  · exact endpoint_of_checks 7 (denominator 7) (weights 7) (by decide) representation_7 (ThreeFalling.check_implies_original (by decide) falling_7)
  · exact endpoint_of_checks 8 (denominator 8) (weights 8) (by decide) representation_8 (ThreeFalling.check_implies_original (by decide) falling_8)
  · exact endpoint_of_checks 9 (denominator 9) (weights 9) (by decide) representation_9 (ThreeFalling.check_implies_original (by decide) falling_9)
  · exact endpoint_of_checks 10 (denominator 10) (weights 10) (by decide) representation_10 (ThreeFalling.check_implies_original (by decide) falling_10)
  · exact endpoint_of_checks 11 (denominator 11) (weights 11) (by decide) representation_11 (ThreeFalling.check_implies_original (by decide) falling_11)
  · exact endpoint_of_checks 12 (denominator 12) (weights 12) (by decide) representation_12 (ThreeFalling.check_implies_original (by decide) falling_12)
  · exact endpoint_of_checks 13 (denominator 13) (weights 13) (by decide) representation_13 (ThreeFalling.check_implies_original (by decide) falling_13)
  · exact endpoint_of_checks 14 (denominator 14) (weights 14) (by decide) representation_14 (ThreeFalling.check_implies_original (by decide) falling_14)
  · exact endpoint_of_checks 15 (denominator 15) (weights 15) (by decide) representation_15 (ThreeFalling.check_implies_original (by decide) falling_15)
  · exact endpoint_of_checks 16 (denominator 16) (weights 16) (by decide) representation_16 (ThreeFalling.check_implies_original (by decide) falling_16)
  · exact endpoint_of_checks 17 (denominator 17) (weights 17) (by decide) representation_17 (ThreeFalling.check_implies_original (by decide) falling_17)
  · exact endpoint_of_checks 18 (denominator 18) (weights 18) (by decide) representation_18 (ThreeFalling.check_implies_original (by decide) falling_18)
  · exact endpoint_of_checks 19 (denominator 19) (weights 19) (by decide) representation_19 (ThreeFalling.check_implies_original (by decide) falling_19)
  · exact endpoint_of_checks 20 (denominator 20) (weights 20) (by decide) representation_20 (ThreeFalling.check_implies_original (by decide) falling_20)
  · exact endpoint_of_checks 21 (denominator 21) (weights 21) (by decide) representation_21 (ThreeFalling.check_implies_original (by decide) falling_21)
  · exact endpoint_of_checks 22 (denominator 22) (weights 22) (by decide) representation_22 (ThreeFalling.check_implies_original (by decide) falling_22)
  · exact endpoint_of_checks 23 (denominator 23) (weights 23) (by decide) representation_23 (ThreeFalling.check_implies_original (by decide) falling_23)
  · exact endpoint_of_checks 24 (denominator 24) (weights 24) (by decide) representation_24 (ThreeFalling.check_implies_original (by decide) falling_24)
  · exact endpoint_of_checks 25 (denominator 25) (weights 25) (by decide) representation_25 (ThreeFalling.check_implies_original (by decide) falling_25)
  · exact endpoint_of_checks 26 (denominator 26) (weights 26) (by decide) representation_26 (ThreeFalling.check_implies_original (by decide) falling_26)
  · exact endpoint_of_checks 27 (denominator 27) (weights 27) (by decide) representation_27 (ThreeFalling.check_implies_original (by decide) falling_27)
  · exact endpoint_of_checks 28 (denominator 28) (weights 28) (by decide) representation_28 (ThreeFalling.check_implies_original (by decide) falling_28)
  · exact endpoint_of_checks 29 (denominator 29) (weights 29) (by decide) representation_29 (ThreeFalling.check_implies_original (by decide) falling_29)
  · exact endpoint_of_checks 30 (denominator 30) (weights 30) (by decide) representation_30 (ThreeFalling.check_implies_original (by decide) falling_30)
  · exact endpoint_of_checks 31 (denominator 31) (weights 31) (by decide) representation_31 (ThreeFalling.check_implies_original (by decide) falling_31)
  · exact endpoint_of_checks 32 (denominator 32) (weights 32) (by decide) representation_32 (ThreeFalling.check_implies_original (by decide) falling_32)
  · exact endpoint_of_checks 33 (denominator 33) (weights 33) (by decide) representation_33 (ThreeFalling.check_implies_original (by decide) falling_33)
  · exact endpoint_of_checks 34 (denominator 34) (weights 34) (by decide) representation_34 (ThreeFalling.check_implies_original (by decide) falling_34)
  · exact endpoint_of_checks 35 (denominator 35) (weights 35) (by decide) representation_35 (ThreeFalling.check_implies_original (by decide) falling_35)
  · exact endpoint_of_checks 36 (denominator 36) (weights 36) (by decide) representation_36 (ThreeFalling.check_implies_original (by decide) falling_36)
  · exact endpoint_of_checks 37 (denominator 37) (weights 37) (by decide) representation_37 (ThreeFalling.check_implies_original (by decide) falling_37)
  · exact endpoint_of_checks 38 (denominator 38) (weights 38) (by decide) representation_38 (ThreeFalling.check_implies_original (by decide) falling_38)
  · exact endpoint_of_checks 39 (denominator 39) (weights 39) (by decide) representation_39 (ThreeFalling.check_implies_original (by decide) falling_39)

#print axioms three_endpoints_checked
end MO121687.Full

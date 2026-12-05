import PairGlobal
import PairTable
import Upper23

namespace Green17Upper.Pair

theorem sharp46 (f : Nat → Bool) (free : NoAP f 46) : tally f 0 46 ≤ 16 :=
  sixteen_in_46 Fast.no_nine_eight nine_in_23 f free

theorem ninety_six (r : Fin 278 → Bool) (hr : RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    tally (color r) 0 278 ≤ 96 :=
  upper96 Fast.no_nine_eight nine_in_23 r hr last penult

#print axioms sharp46
#print axioms ninety_six
end Green17Upper.Pair

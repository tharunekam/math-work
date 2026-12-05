import Upper23
import UpperRollup

/-! Both red-count upper bounds from the exact 23-cell search. -/

namespace Green17Upper

theorem upper110 (r : Fin 278 → Bool) (hr : RedFree r) :
    tally (color r) 0 278 ≤ 110 :=
  max110 nine_in_23 r hr

theorem upper108_blue_tail (r : Fin 278 → Bool) (hr : RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    tally (color r) 0 278 ≤ 108 :=
  max108_blue_tail nine_in_23 r hr last penult

#print axioms upper110
#print axioms upper108_blue_tail
end Green17Upper

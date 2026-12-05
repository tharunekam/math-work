import ReflectionCase
import H4Density

/-! Direct original checks for the extremal 278-site partition published in Ahmed's Table 1. -/
namespace Green17Bridge.ReflectionExample
open Green17Dyadic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def color (i : Fin 278) : Bool := (15297640342397294335524139641531973777077014513121360314171165286200848477956737040 : Nat).testBit i.val

theorem avoidsRed : RedFree color := by decide +kernel
theorem avoidsBlue : BlueFree color := by decide +kernel
theorem redCount : (redPoints color).card=40 := by decide +kernel
theorem mirror (i : Fin 278) : color (Fin.ofNat 278 (277-i.val))=color i := by
  revert i
  decide +kernel
theorem ends : color 276=false ∧ color 277=false ∧ color 273=true := by decide +kernel
theorem exact_differences (d : Fin 140) :
    (0<d.val ∧ ∀ t : Fin 2, color (Fin.ofNat 278 (278-(2-t.val)*d.val))=true)
      ↔ d.val∈[55,69,76,137] := by revert d; decide +kernel
#print axioms avoidsRed
#print axioms avoidsBlue
#print axioms redCount
#print axioms exact_differences
end Green17Bridge.ReflectionExample

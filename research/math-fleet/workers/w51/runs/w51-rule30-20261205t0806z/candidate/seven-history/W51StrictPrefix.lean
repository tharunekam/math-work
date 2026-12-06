import W51WeightedPrefix
import W51StrictScoreBounds
import W51StrictPairTransfer

/-! Specialize the weighted prefix certificate to the 29-cell score. -/
namespace W51.StrictPrefix
open W51.BlackPairDelay W51.StrictPairPotential

def model : W51.WeightedPrefix.Model where
  size := 8376
  root := 8375
  extra := 24
  a := 152
  b := 1291
  value := W51.StrictScoreBounds.value
  lower := W51.StrictScoreBounds.lower
  upper := W51.StrictScoreBounds.upper
  advance := W51.StrictScoreBounds.advance
  root_inside := by decide
  value_range := W51.StrictScoreBounds.value_range
  advance_inside := W51.StrictScoreBounds.advance_inside
  advance_value := W51.StrictScoreBounds.advance_value

abbrev family := W51.WeightedPrefix.family model

theorem law_of_families (checks : ∀ p : Fin 128, 5<delay p.val → family p.val=true) :
    W51.StrictPairTransfer.FiniteLaw := by
  intro word _
  exact W51.WeightedPrefix.finite_law model 5 (by decide +kernel) checks word

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pattern40 : family 40=true := by decide +kernel
theorem pattern107 : family 107=true := by decide +kernel
theorem pattern24 : family 24=true := by decide +kernel

#print axioms model
#print axioms law_of_families
#print axioms pattern40
#print axioms pattern107
#print axioms pattern24
end W51.StrictPrefix

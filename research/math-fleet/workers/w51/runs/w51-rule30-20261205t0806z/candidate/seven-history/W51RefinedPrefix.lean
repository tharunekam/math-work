import W51WeightedPrefix
import W51RefinedScoreBounds
import W51RefinedPairTransfer

/-! Specialize the weighted prefix certificate to the 29-cell score. -/
namespace W51.RefinedPrefix
open W51.BlackPairDelay W51.RefinedPairPotential

def model : W51.WeightedPrefix.Model where
  size := 10577
  root := 10576
  extra := 24
  a := 20
  b := 169
  value := W51.RefinedScoreBounds.value
  lower := W51.RefinedScoreBounds.lower
  upper := W51.RefinedScoreBounds.upper
  advance := W51.RefinedScoreBounds.advance
  root_inside := by decide
  value_range := W51.RefinedScoreBounds.value_range
  advance_inside := W51.RefinedScoreBounds.advance_inside
  advance_value := W51.RefinedScoreBounds.advance_value

abbrev family := W51.WeightedPrefix.family model

theorem law_of_families (checks : ∀ p : Fin 128, 4<delay p.val → family p.val=true) :
    W51.RefinedPairTransfer.FiniteLaw := by
  intro word _
  exact W51.WeightedPrefix.finite_law model 4 (by decide +kernel) checks word

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pattern29 : family 29=true := by decide +kernel
theorem pattern107 : family 107=true := by decide +kernel
theorem pattern5 : family 5=true := by decide +kernel

#print axioms model
#print axioms law_of_families
#print axioms pattern29
#print axioms pattern107
#print axioms pattern5
end W51.RefinedPrefix

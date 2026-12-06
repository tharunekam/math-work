import W51WeightedPrefix
import W51ShortScoreBounds
import W51MovingPairGrowth

/-! Specialize the weighted prefix certificate to the 18-cell score. -/
namespace W51.ShortPrefix
open W51.BlackPairDelay W51.PairPotential

def model : W51.WeightedPrefix.Model where
  size := 666
  root := 665
  extra := 13
  a := 3
  b := 26
  value := W51.ShortScoreBounds.value
  lower := W51.ShortScoreBounds.lower
  upper := W51.ShortScoreBounds.upper
  advance := W51.ShortScoreBounds.advance
  root_inside := by decide
  value_range := W51.ShortScoreBounds.value_range
  advance_inside := W51.ShortScoreBounds.advance_inside
  advance_value := W51.ShortScoreBounds.advance_value

abbrev family := W51.WeightedPrefix.family model

theorem law_of_families (checks : ∀ p : Fin 128, 7<delay p.val → family p.val=true) :
    W51.MovingPair.FiniteLaw := by
  intro word _
  exact W51.WeightedPrefix.finite_law model 7 (by decide +kernel) checks word

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pattern92 : family 92=true := by decide +kernel
theorem pattern124 : family 124=true := by decide +kernel
theorem pattern60 : family 60=true := by decide +kernel

#print axioms model
#print axioms law_of_families
#print axioms pattern92
#print axioms pattern124
#print axioms pattern60
end W51.ShortPrefix

import Width135
import AdjacentThreshold

namespace Green17FirstZero

theorem exact_adjacent_red_threshold (n : Nat) : ForcesThirteen n ↔ 135≤n :=
  exact_width Width135.checked n

#print axioms exact_adjacent_red_threshold
end Green17FirstZero

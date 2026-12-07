prelude
import BitNumerical10070
import EndpointPair
import IntervalAssembly

namespace W388BitNumerical10070

open W388IntervalAssembly

theorem exact_interval :
    SurvivesThrough 105533 anchor ∧ SurvivesThrough 105533 (anchor+760696) ∧
    ∀ n, anchor < n → n < anchor+760696 → ¬ SurvivesThrough 105533 n :=
  consecutive (len := 760695) endpointLeft endpointRight small_divisors

#print axioms exact_interval

end W388BitNumerical10070

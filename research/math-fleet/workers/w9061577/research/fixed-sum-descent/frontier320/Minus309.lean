import Mathlib

namespace W9061577.Minus309

abbrev K := ZMod 139

def form (s t : K) : K :=
  100*s^4+135*s^3*t+20*s^2*t^2+67*s*t^3+15*t^4

def left (s t : K) : K := (100*s-102*t)^26

def right (s t : K) : K := (100*s-5*t)^4*(100*s-54*t)^6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- All affine quartic points fail the necessary global-unit character. -/
theorem no_character_point : ∀ s t : K, form s t=1 → left s t ≠ 35*right s t := by
  decide

/-- A genuine quartic point survives the same test with an explicitly adjusted generator. -/
theorem positive_control : form (-3) 1=1 ∧ left (-3) 1=5*right (-3) 1 := by decide

def character (x y z : K) : K := z^13/(x^2*y^3)

theorem unit_and_generator_values :
    character 2 17 101=1 ∧ character 72 110 108=1 ∧ character 77 51 37=69 ∧
      (69:K)^2=35 ∧ character 123 132 6 ^2=5 := by decide

end W9061577.Minus309

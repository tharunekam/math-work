import Init.Grind

namespace W101.TranslatedBlocks

/-- Area of the consecutive oblongs with short sides t+1, ..., t+n. -/
def area (t : Int) : Nat → Int
  | 0 => 0
  | n + 1 => area t n + (t + (n : Int) + 1) * (t + (n : Int) + 2)

theorem area_formula (t : Int) (n : Nat) :
    12 * area t n = (n : Int) * (3 * (2 * t + (n : Int) + 2)^2 + (n : Int)^2 - 4) := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [area, Int.natCast_succ]
    grind

/-- Each possible square determines an integral factor pair independent of the shift. -/
theorem shift_factors (n : Nat) (m t s : Int) (hsq : (n : Int) = m*m)
    (harea : area t n = s*s) :
    3 * ((2*s - m*(2*t + (n : Int) + 2)) * (2*s + m*(2*t + (n : Int) + 2))) =
      (n : Int) * ((n : Int)^2-4) := by
  have h := area_formula t n
  rw [harea] at h
  grind

end W101.TranslatedBlocks

#print axioms W101.TranslatedBlocks.area_formula
#print axioms W101.TranslatedBlocks.shift_factors

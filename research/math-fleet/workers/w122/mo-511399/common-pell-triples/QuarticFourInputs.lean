import Mathlib

namespace W122.QuarticFourInputs

def middle (t : ℤ) : ℤ := t^2+2
def third (t : ℤ) : ℤ := t^8+4*t^6+5*t^4+t^2-1
def early (t : ℤ) : ℤ := t^2+1
def lowerInput (t : ℤ) : ℤ := (t^2-t+1)^2-1
def upperInput (t : ℤ) : ℤ := (t^2+t+1)^2-1
def regular (t : ℤ) : ℤ := t^6+2*t^4+t^2-2
def productAt (t x : ℤ) : ℤ := (1+x)*(1+middle t*x)*(1+third t*x)

theorem at_early (t : ℤ) :
    productAt t (early t) =
      (middle t * ((middle t)^2-middle t+1) * (middle t-2))^2 := by
  unfold productAt early middle third
  ring

theorem at_lower (t : ℤ) :
    productAt t (lowerInput t) =
      ((t^2-t+1)*(t^3-t^2+2*t-1)*(t^6-t^5+3*t^4-2*t^3+2*t^2-t-1))^2 := by
  unfold productAt lowerInput middle third
  ring

theorem at_upper (t : ℤ) :
    productAt t (upperInput t) =
      ((t^2+t+1)*(t^3+t^2+2*t+1)*(t^6+t^5+3*t^4+2*t^3+2*t^2+t-1))^2 := by
  unfold productAt upperInput middle third
  ring

theorem at_regular (t : ℤ) :
    productAt t (regular t) = ((1+regular t)*(1+middle t*regular t))^2 := by
  unfold productAt regular middle third
  ring

theorem four_distinct_positive_inputs (z : ℤ) (hz : 0 ≤ z) :
    let t := z+2
    1 < middle t ∧ middle t < third t ∧
    0 < early t ∧ early t < lowerInput t ∧ lowerInput t < upperInput t ∧
    upperInput t < regular t ∧
    (∃ y : ℤ, productAt t (early t) = y^2) ∧
    (∃ y : ℤ, productAt t (lowerInput t) = y^2) ∧
    (∃ y : ℤ, productAt t (upperInput t) = y^2) ∧
    (∃ y : ℤ, productAt t (regular t) = y^2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨_, at_early _⟩, ⟨_, at_lower _⟩,
    ⟨_, at_upper _⟩, ⟨_, at_regular _⟩⟩
  all_goals
    rw [← sub_pos]
    simp only [middle, third, early, lowerInput, upperInput, regular]
    ring_nf
    positivity

end W122.QuarticFourInputs

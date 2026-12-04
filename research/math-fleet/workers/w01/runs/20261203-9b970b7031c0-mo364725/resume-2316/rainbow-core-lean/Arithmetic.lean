import Mathlib.Data.Int.Basic

namespace W01MO364725.RainbowCore

def SignedUnit (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem arithmetic_cover (x1 x2 x3 x5 x6 x7 x8 x9 : ℤ)
    (h3 : 0 ≤ x3 ∧ x3 ≤ 2) (h5 : x5 = 1 ∨ x5 = 2)
    (h6 : -1 ≤ x6 ∧ x6 ≤ 0) (h7 : -1 ≤ x7 ∧ x7 ≤ 0)
    (h8 : 0 ≤ x8 ∧ x8 ≤ 1) (h9 : 0 ≤ x9 ∧ x9 ≤ 1)
    (h : (-x7 ≠ x8 ∧ x2-x7+x8 = x5) ∨ (-x6 ≠ x9 ∧ x1-x6+x9 = x5)) :
    SignedUnit (-2*x1 - 2*x3 - 3*x7 + 3*x8) ∨
    SignedUnit (6*x2 + 2*x3 + 5*x6 - 5*x9) ∨
    SignedUnit (6*x3 - 4*x5 - 3*x6 + 3*x7) ∨
    SignedUnit (6*x3 - 4*x5 - 3*x8 + 3*x9) ∨
    SignedUnit (2*x5 + 3*x6 - 3*x8) ∨
    SignedUnit (2*x5 + 3*x7 - 3*x9) := by
  -- A cut separating either indicated pair immediately gives the fifth or sixth minor.
  by_cases h68 : -x6 = x8
  · by_cases h79 : -x7 = x9
    · have sum : x8 + x9 = 1 := by rcases h with ht | ht <;> omega
      have source : x1 = x5 - 1 ∨ x2 = x5 - 1 := by rcases h with ht | ht <;> omega
      have difference : x6 - x7 = 1 ∨ x6 - x7 = -1 := by omega
      by_cases extremes : (x5 = 1 ∧ x3 = 2) ∨ (x5 = 2 ∧ x3 = 0)
      · -- In the two exceptional cases the forced source gives a first or second minor.
        have units : SignedUnit (-2*x1 - 2*x3 - 3*x7 + 3*x8) ∨
            SignedUnit (6*x2 + 2*x3 + 5*x6 - 5*x9) := by
          unfold SignedUnit
          rcases extremes with he | he <;> rcases source with hs | hs <;> omega
        rcases units with hfirst | hsecond
        · exact Or.inl hfirst
        · exact Or.inr (Or.inl hsecond)
      · -- The third and fourth minors are 6*x3-4*x5 plus or minus three.
        have three : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 := by omega
        have units : SignedUnit (6*x3 - 4*x5 - 3*x6 + 3*x7) ∨
            SignedUnit (6*x3 - 4*x5 - 3*x8 + 3*x9) := by
          unfold SignedUnit
          rcases h5 with hs | hs <;> rcases three with hc | hc | hc <;>
            rcases difference with hd | hd <;> omega
        rcases units with hthird | hfourth
        · exact Or.inr (Or.inr (Or.inl hthird))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hfourth)))
    · have sixth : SignedUnit (2*x5 + 3*x7 - 3*x9) := by
        unfold SignedUnit; rcases h5 with hs | hs <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr sixth))))
  · have fifth : SignedUnit (2*x5 + 3*x6 - 3*x8) := by
      unfold SignedUnit; rcases h5 with hs | hs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fifth))))

end W01MO364725.RainbowCore

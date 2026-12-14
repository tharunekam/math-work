import Mathlib

namespace W32OrbitMatching

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem rotationNorm (a b : ℤ) : en (a-b) a = en a b := by
  unfold en
  ring

theorem orthogonalDecomposition (a c : ℤ) :
    en (a+c) (2*c) = en a 0 + en c (2*c) := by
  unfold en
  ring

theorem orthogonalSignSwap (a c : ℤ) :
    en (a+c) (2*c) = en (a-c) (-2*c) := by
  unfold en
  ring

theorem adjacentEdgeNorm (a b : ℤ) :
    en (a-(a-b)) (b-a) = en a b := by
  unfold en
  ring

theorem antipodalAdjacentCross (a b c : Bool) :
    a ≠ b ∨ b ≠ c ∨ c ≠ !a := by
  cases a <;> cases b <;> cases c <;> decide

theorem orbitHallRounding (a b : ℕ) (h : 6*a ≤ 6*b+1) :
    a ≤ b := by omega

theorem innerDiskUnique (r s d p : ℝ)
    (h : r+s < p) (hd : d ≤ r+s) (hp : p ≤ d) : False := by linarith

end W32OrbitMatching

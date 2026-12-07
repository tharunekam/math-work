import PlanarGram
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.SixLevelStar
open Erdos132.PlanarGram

noncomputable section
def unitSquare : ℝ := 3017296-2*Real.sqrt 5480950336
def grid (q t : ℤ) : Plane := !₂[3*(q:ℝ),Real.sqrt 1847*(t:ℝ)]
def centre : Plane := !₂[0,Real.sqrt 2967488]

private theorem nonsquare : ¬IsSquare (5480950336:ℕ) := by
  rintro ⟨z,hz⟩
  rcases le_or_gt z 74033 with h|h
  · have hi : z*z≤74033*74033 := Nat.mul_le_mul h h
    omega
  · have lo : 74034*74034≤z*z := Nat.mul_le_mul h h
    omega

theorem essential : Irrational unitSquare := by
  have h : Irrational (Real.sqrt 5480950336) := by
    simpa using irrational_sqrt_natCast_iff.mpr nonsquare
  have twice : Irrational (2*Real.sqrt 5480950336) := by
    simpa using h.natCast_mul (by decide : (2:ℕ)≠0)
  simpa [unitSquare] using twice.natCast_sub 3017296

theorem positive : 0<unitSquare := by
  have sq : (Real.sqrt 5480950336)^2=5480950336 := Real.sq_sqrt (by norm_num)
  have z := Real.sqrt_nonneg (5480950336:ℝ)
  have lt : Real.sqrt 5480950336<75000 := by nlinarith only [sq,z]
  unfold unitSquare
  linarith

theorem frozen_grid (q t r u : ℤ) :
    sqDist (grid q t) (grid r u)=((9*(q-r)^2+1847*(t-u)^2:ℤ):ℝ) := by
  rw [sqDist_coords]
  change (3*(q:ℝ)-3*(r:ℝ))^2+(Real.sqrt 1847*(t:ℝ)-Real.sqrt 1847*(u:ℝ))^2=_
  push_cast
  calc
    _ = 9*((q:ℝ)-(r:ℝ))^2+(Real.sqrt 1847)^2*((t:ℝ)-(u:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤1847)]

theorem frozen_axis (q : ℤ) : sqDist centre (grid q 0)=((9*q^2+2967488:ℤ):ℝ) := by
  rw [sqDist_coords]
  change (0-3*(q:ℝ))^2+(Real.sqrt 2967488-Real.sqrt 1847*(0:ℝ))^2=_
  push_cast
  have sq : (Real.sqrt 2967488)^2=2967488 := Real.sq_sqrt (by norm_num)
  nlinarith only [sq]

theorem marked (q t : ℤ) (row : 9*q^2+2967488+1847*t^2=3017296*t) :
    sqDist centre (grid q t)=(t:ℝ)*unitSquare := by
  have row' : 9*(q:ℝ)^2+2967488+1847*(t:ℝ)^2=3017296*(t:ℝ) := by exact_mod_cast row
  have product : Real.sqrt 2967488*Real.sqrt 1847=Real.sqrt 5480950336 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2967488)]
    norm_num
  rw [sqDist_coords]
  change (0-3*(q:ℝ))^2+(Real.sqrt 2967488-Real.sqrt 1847*(t:ℝ))^2=_
  calc
    _ = 9*(q:ℝ)^2+(Real.sqrt 2967488)^2+(Real.sqrt 1847)^2*(t:ℝ)^2 -
          2*(t:ℝ)*(Real.sqrt 2967488*Real.sqrt 1847) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2967488),
        Real.sq_sqrt (by norm_num : (0:ℝ)≤1847),product]
      unfold unitSquare
      linear_combination row'

theorem six_marks :
    sqDist centre (grid 73 1)=unitSquare ∧
    sqDist centre (grid 1004 4)=4*unitSquare ∧
    sqDist centre (grid 2232 16)=16*unitSquare ∧
    sqDist centre (grid 4504 64)=64*unitSquare ∧
    sqDist centre (grid 8488 256)=256*unitSquare ∧
    sqDist centre (grid 11304 1024)=1024*unitSquare := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using marked 73 1 (by decide)
  · simpa using marked 1004 4 (by decide)
  · simpa using marked 2232 16 (by decide)
  · simpa using marked 4504 64 (by decide)
  · simpa using marked 8488 256 (by decide)
  · simpa using marked 11304 1024 (by decide)

end
end Erdos132.SixLevelStar
#print axioms Erdos132.SixLevelStar.essential
#print axioms Erdos132.SixLevelStar.positive
#print axioms Erdos132.SixLevelStar.frozen_grid
#print axioms Erdos132.SixLevelStar.frozen_axis
#print axioms Erdos132.SixLevelStar.marked
#print axioms Erdos132.SixLevelStar.six_marks

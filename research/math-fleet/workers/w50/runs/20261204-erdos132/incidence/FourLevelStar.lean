import PlanarGram
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.FourLevelStar
open Erdos132.PlanarGram

noncomputable section

def unitSquare : ℝ := 380-2*Real.sqrt 379
def lattice (q t : ℤ) : Plane := !₂[Real.sqrt 45*(q:ℝ),(t:ℝ)]
def centre : Plane := !₂[0,Real.sqrt 379]

theorem irrational_unit : Irrational unitSquare := by
  have h : Irrational (Real.sqrt 379) := by
    simpa using (show Nat.Prime 379 by decide).irrational_sqrt
  have twice : Irrational (2*Real.sqrt 379) := by
    simpa using h.natCast_mul (by decide : (2:ℕ)≠0)
  simpa [unitSquare] using twice.natCast_sub 380

theorem positive_unit : 0<unitSquare := by
  have sq : (Real.sqrt 379)^2=379 := Real.sq_sqrt (by norm_num)
  have non := Real.sqrt_nonneg (379:ℝ)
  have lt : Real.sqrt 379<20 := by nlinarith only [sq,non]
  unfold unitSquare
  linarith

/-- All squares between axis and leaf sites, or between two leaves, are integers. -/
theorem lattice_sq (q t r u : ℤ) :
    sqDist (lattice q t) (lattice r u)=((45*(q-r)^2+(t-u)^2:ℤ):ℝ) := by
  rw [sqDist_coords]
  change (Real.sqrt 45*(q:ℝ)-Real.sqrt 45*(r:ℝ))^2+((t:ℝ)-(u:ℝ))^2=_
  push_cast
  calc
    _ = (Real.sqrt 45)^2*((q:ℝ)-(r:ℝ))^2+((t:ℝ)-(u:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤45)]

theorem centre_axis (q : ℤ) :
    sqDist centre (lattice q 0)=((45*q^2+379:ℤ):ℝ) := by
  rw [sqDist_coords]
  change (0-Real.sqrt 45*(q:ℝ))^2+(Real.sqrt 379-0)^2=_
  push_cast
  calc
    _ = (Real.sqrt 45)^2*(q:ℝ)^2+(Real.sqrt 379)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤45),Real.sq_sqrt (by norm_num : (0:ℝ)≤379)]

theorem marked (q t : ℤ) (row : 45*q^2=(t-1)*(379-t)) :
    sqDist centre (lattice q t)=(t:ℝ)*unitSquare := by
  have row' : 45*(q:ℝ)^2=((t:ℝ)-1)*(379-(t:ℝ)) := by exact_mod_cast row
  rw [sqDist_coords]
  change (0-Real.sqrt 45*(q:ℝ))^2+(Real.sqrt 379-(t:ℝ))^2=_
  calc
    _ = (Real.sqrt 45)^2*(q:ℝ)^2+(Real.sqrt 379)^2-2*(t:ℝ)*Real.sqrt 379+(t:ℝ)^2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤45),Real.sq_sqrt (by norm_num : (0:ℝ)≤379),row']
      unfold unitSquare
      ring

theorem four_marks :
    sqDist centre (lattice 0 1)=unitSquare ∧
    sqDist centre (lattice 5 4)=4*unitSquare ∧
    sqDist centre (lattice 11 16)=16*unitSquare ∧
    sqDist centre (lattice 21 64)=64*unitSquare := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using marked 0 1 (by decide)
  · simpa using marked 5 4 (by decide)
  · simpa using marked 11 16 (by decide)
  · simpa using marked 21 64 (by decide)

end
end Erdos132.FourLevelStar
#print axioms Erdos132.FourLevelStar.irrational_unit
#print axioms Erdos132.FourLevelStar.positive_unit
#print axioms Erdos132.FourLevelStar.lattice_sq
#print axioms Erdos132.FourLevelStar.centre_axis
#print axioms Erdos132.FourLevelStar.marked
#print axioms Erdos132.FourLevelStar.four_marks

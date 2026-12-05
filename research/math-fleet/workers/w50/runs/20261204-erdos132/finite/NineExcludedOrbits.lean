import PlanarGram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Erdos132.NineExcludedOrbits

open Erdos132.PlanarGram

/-- Position of the upper-triangular edge in a nine-site lexicographic word. -/
def position (i j : Fin 9) : Nat := i.val*(17-i.val)/2+(j.val-i.val-1)

/-- Labels are normalized squared lengths and the scale is a positive squared length. -/
def Realizes (word : List Nat) (lengths : List ℝ) (s : ℝ) (p : Fin 9 → Plane) : Prop :=
  ∀ i j, i<j → sqDist (p i) (p j) = s*(lengths.getD (word.getD (position i j) 0) 0)

def word24 : List Nat := [0,0,1,1,0,0,1,1,2,1,0,3,1,1,0,0,1,1,3,0,1,4,1,0,5,0,0,1,0,5,2,2,4,4,2,4]
noncomputable def lengths24 : List ℝ := [1,-1,4,5,-4,-5]

theorem impossible24 {s : ℝ} (hs : 0<s) (p : Fin 9 → Plane) : ¬Realizes word24 lengths24 s p := by
  intro realization
  have bad := realization 0 3 (by decide)
  have fixed : lengths24.getD (word24.getD (position 0 3) 0) 0 = (-1) := by
    norm_num [lengths24,word24,position,List.getD]
  rw [fixed] at bad
  have nonnegative : 0 ≤ sqDist (p 0) (p 3) := sq_nonneg _
  nlinarith

def word567 : List Nat := [0,1,2,3,4,2,0,4,2,1,0,2,4,3,4,0,4,3,0,2,4,2,0,3,4,4,1,5,3,2,3,5,2,1,2,2]
noncomputable def lengths567 : List ℝ := [1,(5/4),(-1/4),-1,(1/4),(-9/4)]

theorem impossible567 {s : ℝ} (hs : 0<s) (p : Fin 9 → Plane) : ¬Realizes word567 lengths567 s p := by
  intro realization
  have bad := realization 1 2 (by decide)
  have fixed : lengths567.getD (word567.getD (position 1 2) 0) 0 = (-1/4) := by
    norm_num [lengths567,word567,position,List.getD]
  rw [fixed] at bad
  have nonnegative : 0 ≤ sqDist (p 1) (p 2) := sq_nonneg _
  nlinarith

/-- The other four excluded algebraic systems have no real parameter. -/
theorem no_real_parameter (x : ℝ) :
    19-4*x+x^2 ≠ 0 ∧ 31-8*x+x^2 ≠ 0 ∧ 4+x+x^2 ≠ 0 ∧ 4-x+x^2 ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (x-2)]
  · nlinarith [sq_nonneg (x-4)]
  · nlinarith [sq_nonneg (2*x+1)]
  · nlinarith [sq_nonneg (2*x-1)]

end Erdos132.NineExcludedOrbits
#print axioms Erdos132.NineExcludedOrbits.impossible24
#print axioms Erdos132.NineExcludedOrbits.impossible567
#print axioms Erdos132.NineExcludedOrbits.no_real_parameter

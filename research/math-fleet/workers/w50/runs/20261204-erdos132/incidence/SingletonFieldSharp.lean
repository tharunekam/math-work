import SingletonCircleCubes
import Mathlib.NumberTheory.Real.Irrational

namespace Erdos132.SingletonSharp
open Erdos132.CircleCubes

inductive Site where
  | line (abscissa : ℚ)
  | apex
  | left
  | right
deriving DecidableEq

noncomputable def point : Site → XY
  | .line r => ((r:ℝ),0)
  | .apex => (0,Real.sqrt 2)
  | .left => (-1,Real.sqrt 3)
  | .right => (1,Real.sqrt 3)

def marked : Site → Site → Bool
  | .apex,.left | .apex,.right | .left,.apex | .right,.apex => true
  | _,_ => false

noncomputable def exceptional : ℝ := 6-2*Real.sqrt 6

theorem exceptional_irrational : Irrational exceptional := by
  have irrational : Irrational (Real.sqrt 6) := by decide
  intro h
  obtain ⟨q,hq⟩ := h
  apply irrational.ne_rat ((6-q)/2)
  push_cast
  unfold exceptional at hq
  linarith

private theorem geometric_mean : Real.sqrt 2*Real.sqrt 3=Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  norm_num

/-- The two apex-to-leaf pairs have the same irrational squared length.
Every other squared length, including all chords to rational line sites, is rational. -/
theorem values (i j : Site) :
    if marked i j then dSq (point i) (point j)=exceptional
    else ∃ r : ℚ, dSq (point i) (point j)=(r:ℝ) := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h6 := geometric_mean
  cases i with
  | line r =>
    cases j with
    | line s =>
      refine ⟨(r-s)^2,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | apex =>
      refine ⟨r^2+2,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | left =>
      refine ⟨(r+1)^2+3,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | right =>
      refine ⟨(r-1)^2+3,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
  | apex =>
    cases j with
    | line s =>
      refine ⟨s^2+2,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | apex =>
      refine ⟨0,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | left =>
      simp only [marked,point,dSq,exceptional,if_true]
      nlinarith [h2,h3,h6]
    | right =>
      simp only [marked,point,dSq,exceptional,if_true]
      nlinarith [h2,h3,h6]
  | left =>
    cases j with
    | line s =>
      refine ⟨(s+1)^2+3,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | apex =>
      simp only [marked,point,dSq,exceptional,if_true]
      nlinarith [h2,h3,h6]
    | left =>
      refine ⟨0,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | right =>
      refine ⟨4,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
  | right =>
    cases j with
    | line s =>
      refine ⟨(s-1)^2+3,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | apex =>
      simp only [marked,point,dSq,exceptional,if_true]
      nlinarith [h2,h3,h6]
    | left =>
      refine ⟨4,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]
    | right =>
      refine ⟨0,?_⟩
      simp [point,dSq]
      <;> push_cast
      <;> nlinarith [h2,h3]

end Erdos132.SingletonSharp
#print axioms Erdos132.SingletonSharp.exceptional_irrational
#print axioms Erdos132.SingletonSharp.values

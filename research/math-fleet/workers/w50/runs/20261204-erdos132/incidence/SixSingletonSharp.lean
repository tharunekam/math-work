import PlanarGram
import SixSingletonRows
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Erdos132.SixSingletonSharp
open Erdos132.PlanarGram Erdos132.SixSingletonRows
open Erdos132.SixSingletonRows.Site

noncomputable section

def coords (t : ℝ) : Site → ℝ × ℝ
  | a => (0,0) | b => (1,0) | c => (0,1) | d => (1,1)
  | y => (1/2,t/2) | z => (t/2,1/2)

def point (t : ℝ) (i : Site) : Plane := !₂[(coords t i).1,(coords t i).2]

private theorem coord_zero (t : ℝ) (i : Site) : point t i 0=(coords t i).1 := rfl
private theorem coord_one (t : ℝ) (i : Site) : point t i 1=(coords t i).2 := rfl

def value (t : ℝ) : Nat → ℝ
  | 0 => 0 | 1 => 1 | 2 => 2 | _ => 2-t

theorem table (t : ℝ) (ht : t^2=3) (i j : Site) :
    sqDist (point t i) (point t j)=value t (kind i j) := by
  rw [sqDist_coords]
  simp only [coord_zero,coord_one]
  cases i <;> cases j <;> norm_num [coords,kind,value] <;> nlinarith only [ht]

theorem injective (t : ℝ) (ht : t^2=3) (lt : t<2) : Function.Injective (point t) := by
  intro i j eq
  have zero : value t (kind i j)=0 := by
    rw [← table t ht i j,eq]
    simp [sqDist]
  rcases alphabet i j with h|h|h|h
  · exact (zero_iff i j).mp h
  · rw [h] at zero
    norm_num [value] at zero
  · rw [h] at zero
    norm_num [value] at zero
  · rw [h] at zero
    change 2-t=0 at zero
    linarith

theorem essential : Irrational (2-Real.sqrt 3) := by
  have h : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  simpa using h.natCast_sub 2

theorem frozen (t : ℝ) (ht : t^2=3) {i j : Site} (fixed : kind i j≠3) :
    ∃ q : ℚ, sqDist (point t i) (point t j)=(q:ℝ) := by
  rw [table t ht]
  rcases alphabet i j with h|h|h|h
  · exact ⟨0,by simp [h,value]⟩
  · exact ⟨1,by simp [h,value]⟩
  · exact ⟨2,by simp [h,value]⟩
  · exact False.elim (fixed h)

/-- The root sign changes exactly the five pairs in category 3. All other
nonzero squared lengths are rational and both placements are injective. -/
theorem realization :
    let t := Real.sqrt 3
    Function.Injective (point t) ∧ Function.Injective (point (-t)) ∧
    Irrational (2-t) ∧ 2-t≠2+t ∧
    ∀ i j, sqDist (point t i) (point t j)=value t (kind i j) ∧
      sqDist (point (-t) i) (point (-t) j)=value (-t) (kind i j) := by
  let t := Real.sqrt 3
  have sq : t^2=3 := Real.sq_sqrt (by norm_num)
  have sq' : (-t)^2=3 := by simpa only [neg_sq] using sq
  have pos : 0<t := Real.sqrt_pos.mpr (by norm_num)
  have lt : t<2 := by nlinarith only [sq,pos]
  exact ⟨injective t sq lt,injective (-t) sq' (by linarith only [pos]),essential,
    by linarith only [pos],fun i j => ⟨table t sq i j,table (-t) sq' i j⟩⟩

end
end Erdos132.SixSingletonSharp
#print axioms Erdos132.SixSingletonSharp.table
#print axioms Erdos132.SixSingletonSharp.injective
#print axioms Erdos132.SixSingletonSharp.essential
#print axioms Erdos132.SixSingletonSharp.frozen
#print axioms Erdos132.SixSingletonSharp.realization

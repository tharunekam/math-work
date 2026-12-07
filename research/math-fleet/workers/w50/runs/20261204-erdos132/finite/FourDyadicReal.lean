import FourDyadicSharp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GrindInstances

namespace Erdos132.FourDyadicReal
open Erdos132.FourDyadicSharp

/-- For every parameter in this interval, these four actual real sites
have four fixed squares and two squares differing by a factor of four.
All coordinates are scaled by four relative to the unit-base construction. -/
theorem realize (s : ℝ) (lo : 1<s) (hi : s<3/2) :
    ∃ u v : ℝ, 0<v ∧
      squared 0 0 4 0=(16:ℝ) ∧ squared 0 0 1 0=(1:ℝ) ∧
      squared 4 0 1 0=(9:ℝ) ∧ squared 0 0 (2*u) (2*v)=4 ∧
      squared 4 0 (2*u) (2*v)=16*s ∧ squared 1 0 (2*u) (2*v)=4*s := by
  let u := 5/4-s
  have ul : -1<u := by dsimp [u]; linarith
  have uh : u<1 := by dsimp [u]; linarith
  have rad : 0<1-u^2 := by
    nlinarith only [mul_pos (sub_pos.mpr uh) (show 0<1+u by linarith only [ul])]
  let v := Real.sqrt (1-u^2)
  have vp : 0<v := Real.sqrt_pos.mpr rad
  have unit : u^2+v^2=1 := by
    dsimp only [v]
    rw [Real.sq_sqrt rad.le]
    ring
  obtain ⟨ab,ac,bc,ay,by',cy⟩ := squares u v unit
  exact ⟨u,v,vp,ab,ac,bc,ay,by dsimp [u] at by'; linarith only [by'],
    by dsimp [u] at cy; linarith only [cy]⟩

end Erdos132.FourDyadicReal
#print axioms Erdos132.FourDyadicReal.realize

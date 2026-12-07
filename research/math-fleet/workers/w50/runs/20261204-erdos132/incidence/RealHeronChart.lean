import HeronFrameTransport
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos132.RealHeronChart
open Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport

/-- A positive anchor realizes an entire squared-distance table exactly.
The input is the five-site metric identity, independent of any rarity assumption. -/
theorem realize {ι : Type*} (s : ι → ι → ℝ) (o b c : ι) (dp : 0<s o b)
    (hp : 0<heron (s o b) (s o c) (s b c)) (row : ∀ i j, Equation s o b c i j) :
    ∃ v : ι → Vector ℝ, ∀ i j, squared (v i) (v j)=s i j := by
  let d := s o b
  let h := heron d (s o c) (s b c)
  let X (i : ι) := along d (s o i) (s b i)
  let Y (i : ι) := transverse d (s o c) (s o i) (s c i) (X c) (X i)
  let r := Real.sqrt h
  let g := Real.sqrt (4*d*h)
  have hpos : 0<h := hp
  have dpos : 0<d := dp
  have scale : 0<4*d*h := by positivity
  have root : r^2=h := Real.sq_sqrt hpos.le
  have norm : g^2=4*d*h := Real.sq_sqrt scale.le
  refine ⟨fun i => (r*X i/g,Y i/g),?_⟩
  intro i j
  have z : 4*d*h*s i j=h*(X i-X j)^2+(Y i-Y j)^2 := row i j
  calc
    _ = (r^2*(X i-X j)^2+(Y i-Y j)^2)/g^2 := by unfold squared; dsimp; ring
    _ = s i j := by
      rw [root,norm,← z]
      exact (div_eq_iff scale.ne').mpr (mul_comm _ _)

/-- Strict positivity of any nonzero squared entry follows from the same frame. -/
theorem positive_entry {ι : Type*} (v : ι → Vector ℝ) (i j : ι)
    (nz : squared (v i) (v j)≠0) : 0<squared (v i) (v j) :=
  lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) nz.symm

end Erdos132.RealHeronChart
#print axioms Erdos132.RealHeronChart.realize
#print axioms Erdos132.RealHeronChart.positive_entry

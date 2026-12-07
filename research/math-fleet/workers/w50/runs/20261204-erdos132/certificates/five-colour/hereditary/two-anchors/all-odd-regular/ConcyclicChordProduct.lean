import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination

namespace Erdos132.RegularCoreRecognition
open ComplexConjugate

private theorem square_conj (x : ℂ) : x*conj x=((‖x‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Distinct intersections of a line of equal chords from x with the same
origin-centered circle have product x² in complex coordinates. -/
theorem chord_pair {x y z : ℂ} (hx : x≠0) (yz : y≠z)
    (ny : ‖y‖=‖x‖) (nz : ‖z‖=‖x‖) (equal : ‖x-y‖=‖x-z‖) : y*z=x^2 := by
  have hy : y*conj y=x*conj x := by rw [square_conj,square_conj,ny]
  have hz : z*conj z=x*conj x := by rw [square_conj,square_conj,nz]
  have h : (x-y)*conj (x-y)=(x-z)*conj (x-z) := by rw [square_conj,square_conj,equal]
  rw [map_sub,map_sub] at h
  have balance : x*conj y-x*conj z+y*conj x-z*conj x=0 := by
    linear_combination -h+hy-hz
  have fact : (y-z)*(y*z-x^2)*conj x=0 := by
    calc
      _ = (y-z)*conj x*(y*z)-x*(x*conj x)*(y-z) := by ring
      _ = (y*conj x-z*conj x)*(y*z)+x*((y*conj y)*z-(z*conj z)*y) := by rw [hy,hz];ring
      _ = (x*conj y-x*conj z+y*conj x-z*conj x)*(y*z) := by ring
      _ = 0 := by rw [balance,zero_mul]
  have nc : conj x≠0 := fun h => hx (by simpa using congrArg (fun a : ℂ => conj a) h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right nc)).resolve_left
    (sub_ne_zero.mpr yz))

end Erdos132.RegularCoreRecognition
#print axioms Erdos132.RegularCoreRecognition.chord_pair

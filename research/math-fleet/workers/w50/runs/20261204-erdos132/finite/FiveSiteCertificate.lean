import MixedGram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Certificate data from alonamit1729/planar-distance-sets,
commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. The theorem checks its identity by `ring`. -/
namespace Erdos132.PatternCertificate
open Erdos132.PlanarGram Erdos132.MixedGram

/-- This exact edge-colouring has no realization by distinct points in the Euclidean plane. -/
theorem exclude_0_0_1_2_1_3_2_3_2_2 (p : Fin 5 → Plane) (x : Fin 4 → ℝ)
    (hp : Function.Injective p) (hx : Function.Injective x)
    (h_0_1 : sqDist (p 0) (p 1) = x 0)
    (h_0_2 : sqDist (p 0) (p 2) = x 0)
    (h_0_3 : sqDist (p 0) (p 3) = x 1)
    (h_0_4 : sqDist (p 0) (p 4) = x 2)
    (h_1_2 : sqDist (p 1) (p 2) = x 1)
    (h_1_3 : sqDist (p 1) (p 3) = x 3)
    (h_1_4 : sqDist (p 1) (p 4) = x 2)
    (h_2_3 : sqDist (p 2) (p 3) = x 3)
    (h_2_4 : sqDist (p 2) (p 4) = x 2)
    (h_3_4 : sqDist (p 3) (p 4) = x 2)
    : False := by
  have h_1_1 : sqDist (p 1) (p 1) = 0 := by simp [sqDist]
  have h_2_1 : sqDist (p 2) (p 1) = x 1 := by
    calc sqDist (p 2) (p 1) = sqDist (p 1) (p 2) :=
           congrArg (fun t : ℝ => t^2) (dist_comm (p 2) (p 1))
         _ = x 1 := h_1_2
  have h_2_2 : sqDist (p 2) (p 2) = 0 := by simp [sqDist]
  have h_3_1 : sqDist (p 3) (p 1) = x 3 := by
    calc sqDist (p 3) (p 1) = sqDist (p 1) (p 3) :=
           congrArg (fun t : ℝ => t^2) (dist_comm (p 3) (p 1))
         _ = x 3 := h_1_3
  have h_3_2 : sqDist (p 3) (p 2) = x 3 := by
    calc sqDist (p 3) (p 2) = sqDist (p 2) (p 3) :=
           congrArg (fun t : ℝ => t^2) (dist_comm (p 3) (p 2))
         _ = x 3 := h_2_3
  have h_3_3 : sqDist (p 3) (p 3) = 0 := by simp [sqDist]
  let m0 : ℝ := (x 0 + x 0 - 0) * ((x 0 + x 0 - 0) * (x 1 + x 1 - 0) - (x 0 + x 1 - x 3) * (x 1 + x 0 - x 3)) -
      (x 0 + x 0 - x 1) * ((x 0 + x 0 - x 1) * (x 1 + x 1 - 0) - (x 0 + x 1 - x 3) * (x 1 + x 0 - x 3)) +
      (x 0 + x 1 - x 3) * ((x 0 + x 0 - x 1) * (x 1 + x 0 - x 3) - (x 0 + x 0 - 0) * (x 1 + x 0 - x 3))
  have zero0 : m0 = 0 := by
    have h := minor_zero (p 0) ![p 1, p 2, p 3] ![p 1, p 2, p 3]
    change (entry (p 0) (p 1) (p 1)) * ((entry (p 0) (p 2) (p 2)) * (entry (p 0) (p 3) (p 3)) - (entry (p 0) (p 2) (p 3)) * (entry (p 0) (p 3) (p 2))) -
      (entry (p 0) (p 1) (p 2)) * ((entry (p 0) (p 2) (p 1)) * (entry (p 0) (p 3) (p 3)) - (entry (p 0) (p 2) (p 3)) * (entry (p 0) (p 3) (p 1))) +
      (entry (p 0) (p 1) (p 3)) * ((entry (p 0) (p 2) (p 1)) * (entry (p 0) (p 3) (p 2)) - (entry (p 0) (p 2) (p 2)) * (entry (p 0) (p 3) (p 1))) = 0 at h
    simpa only [m0, entry, h_0_1, h_0_2, h_0_3, h_1_1, h_1_2, h_1_3, h_2_1, h_2_2, h_2_3, h_3_1, h_3_2, h_3_3] using h
  let m1 : ℝ := (x 0 + x 0 - 0) * ((x 0 + x 1 - x 3) * (x 1 + x 2 - x 2) - (x 0 + x 2 - x 2) * (x 1 + x 1 - 0)) -
      (x 0 + x 1 - x 3) * ((x 0 + x 0 - x 1) * (x 1 + x 2 - x 2) - (x 0 + x 2 - x 2) * (x 1 + x 0 - x 3)) +
      (x 0 + x 2 - x 2) * ((x 0 + x 0 - x 1) * (x 1 + x 1 - 0) - (x 0 + x 1 - x 3) * (x 1 + x 0 - x 3))
  have zero1 : m1 = 0 := by
    have h := minor_zero (p 0) ![p 1, p 2, p 3] ![p 1, p 3, p 4]
    change (entry (p 0) (p 1) (p 1)) * ((entry (p 0) (p 2) (p 3)) * (entry (p 0) (p 3) (p 4)) - (entry (p 0) (p 2) (p 4)) * (entry (p 0) (p 3) (p 3))) -
      (entry (p 0) (p 1) (p 3)) * ((entry (p 0) (p 2) (p 1)) * (entry (p 0) (p 3) (p 4)) - (entry (p 0) (p 2) (p 4)) * (entry (p 0) (p 3) (p 1))) +
      (entry (p 0) (p 1) (p 4)) * ((entry (p 0) (p 2) (p 1)) * (entry (p 0) (p 3) (p 3)) - (entry (p 0) (p 2) (p 3)) * (entry (p 0) (p 3) (p 1))) = 0 at h
    simpa only [m1, entry, h_0_1, h_0_2, h_0_3, h_0_4, h_1_1, h_1_3, h_1_4, h_2_1, h_2_3, h_2_4, h_3_1, h_3_3, h_3_4] using h
  have nz0 : x 1 ≠ 0 := by
    rw [← h_0_3]
    exact ne_of_gt (sqDist_pos (hp.ne (by decide : (0 : Fin 5) ≠ 3)))
  have nz1 : (x 0 - x 3) ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 4) ≠ 3))
  have identity : 2 * x 1 * ((x 0 - x 3))^2 = ((-1)) * m0 + ((-4)) * m1 := by
    dsimp only [m0, m1]
    ring
  have nonzero : 2 * x 1 * ((x 0 - x 3))^2 ≠ 0 := (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) nz0) (pow_ne_zero 2 nz1))
  apply nonzero
  rw [identity, zero0, zero1] <;> ring

end Erdos132.PatternCertificate

#print axioms Erdos132.PatternCertificate.exclude_0_0_1_2_1_3_2_3_2_2

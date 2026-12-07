import PatternRestriction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Notation

namespace Erdos132.TenEightTerminal
open Erdos132.PlanarGram Erdos132.PatternSoundness Erdos132.PatternRestriction
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def pat215 : Colouring 5 5 := ![![0,0,1,2,2],![0,0,3,4,3],![1,3,0,4,3],![2,4,4,0,2],![2,3,3,2,0]]

theorem impossible215 : ¬Realizable pat215 := by
  rintro ⟨p,x,pi,xi,edge⟩
  have hits : ∀c : Fin 5,∃i j : Fin 5,i<j ∧ pat215 i j=c := by decide +kernel
  have positive (i : Fin 5) : x i≠0 := colour_ne_zero p pi pat215 x edge hits i
  have diff (i j : Fin 5) (h : i≠j) : x i-x j≠0 := sub_ne_zero.mpr (xi.ne h)
  apply excludes_pattern p pat215 x edge [(((1 : ℝ) * (x 2)),⟨0,![1,2,4],![1,2,4]⟩),(((-1 : ℝ) * (x 3)),⟨0,![1,3,4],![1,3,4]⟩),(((-1 : ℝ) * (x 3)),⟨0,![2,3,4],![2,3,4]⟩),(((1 : ℝ) * (x 2)),⟨1,![2,3,4],![2,3,4]⟩)] (lhs := (2 : ℝ) * (x 2) * (x 3) * (x 0 - x 4) * (x 1 - x 4))
  · exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (positive 2)) (positive 3)) (diff 0 4 (by decide))) (diff 1 4 (by decide)))
  · change (2 : ℝ) * (x 2) * (x 3) * (x 0 - x 4) * (x 1 - x 4) = (((1 : ℝ) * (x 2)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 3) * (x 2 + x 1 - x 3)) - (x 0 + x 1 - x 3) * ((x 1 + x 0 - x 3) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 3) * (x 2 + x 0 - x 3)) + (x 0 + x 2 - x 3) * ((x 1 + x 0 - x 3) * (x 2 + x 1 - x 3) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 3))) + (((-1 : ℝ) * (x 3)) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 2 - x 2)) - (x 0 + x 2 - x 4) * ((x 2 + x 0 - x 4) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 0 - x 3)) + (x 0 + x 2 - x 3) * ((x 2 + x 0 - x 4) * (x 2 + x 2 - x 2) - (x 2 + x 2 - 0) * (x 2 + x 0 - x 3))) + (((-1 : ℝ) * (x 3)) * ((x 1 + x 1 - 0) * ((x 2 + x 2 - 0) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 2 - x 2)) - (x 1 + x 2 - x 4) * ((x 2 + x 1 - x 4) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 1 - x 3)) + (x 1 + x 2 - x 3) * ((x 2 + x 1 - x 4) * (x 2 + x 2 - x 2) - (x 2 + x 2 - 0) * (x 2 + x 1 - x 3))) + (((1 : ℝ) * (x 2)) * ((x 3 + x 3 - 0) * ((x 4 + x 4 - 0) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 2) * (x 3 + x 4 - x 2)) - (x 3 + x 4 - x 4) * ((x 4 + x 3 - x 4) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 2) * (x 3 + x 3 - x 3)) + (x 3 + x 3 - x 3) * ((x 4 + x 3 - x 4) * (x 3 + x 4 - x 2) - (x 4 + x 4 - 0) * (x 3 + x 3 - x 3))) + 0))))
    ring

#print axioms Erdos132.TenEightTerminal.impossible215

def pat229 : Colouring 5 5 := ![![0,0,1,2,3],![0,0,1,2,3],![1,1,0,4,4],![2,2,4,0,4],![3,3,4,4,0]]

theorem impossible229 : ¬Realizable pat229 := by
  rintro ⟨p,x,pi,xi,edge⟩
  have hits : ∀c : Fin 5,∃i j : Fin 5,i<j ∧ pat229 i j=c := by decide +kernel
  have positive (i : Fin 5) : x i≠0 := colour_ne_zero p pi pat229 x edge hits i
  have diff (i j : Fin 5) (h : i≠j) : x i-x j≠0 := sub_ne_zero.mpr (xi.ne h)
  apply excludes_pattern p pat229 x edge [(((1 : ℝ)),⟨0,![1,2,3],![1,2,3]⟩),(((1 : ℝ)),⟨0,![1,2,4],![1,2,4]⟩),(((1 : ℝ)),⟨0,![1,3,4],![1,3,4]⟩),(((-2 : ℝ)),⟨0,![1,2,3],![1,2,4]⟩),(((2 : ℝ)),⟨0,![1,2,3],![1,3,4]⟩),(((-2 : ℝ)),⟨0,![1,2,4],![1,3,4]⟩)] (lhs := (6 : ℝ) * (x 0) * (x 4) ^ 2)
  · exact (mul_ne_zero (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) (positive 0)) (pow_ne_zero 2 (positive 4)))
  · change (6 : ℝ) * (x 0) * (x 4) ^ 2 = (((1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 4) * (x 2 + x 1 - x 4)) - (x 0 + x 1 - x 1) * ((x 1 + x 0 - x 1) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 4) * (x 2 + x 0 - x 2)) + (x 0 + x 2 - x 2) * ((x 1 + x 0 - x 1) * (x 2 + x 1 - x 4) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 2))) + (((1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 4) * (x 3 + x 1 - x 4)) - (x 0 + x 1 - x 1) * ((x 1 + x 0 - x 1) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 4) * (x 3 + x 0 - x 3)) + (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 1) * (x 3 + x 1 - x 4) - (x 1 + x 1 - 0) * (x 3 + x 0 - x 3))) + (((1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 2 - x 4)) - (x 0 + x 2 - x 2) * ((x 2 + x 0 - x 2) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 0 - x 3)) + (x 0 + x 3 - x 3) * ((x 2 + x 0 - x 2) * (x 3 + x 2 - x 4) - (x 2 + x 2 - 0) * (x 3 + x 0 - x 3))) + (((-2 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 4) * (x 2 + x 1 - x 4)) - (x 0 + x 1 - x 1) * ((x 1 + x 0 - x 1) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 4) * (x 2 + x 0 - x 2)) + (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 1) * (x 2 + x 1 - x 4) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 2))) + (((2 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 4) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 4) * (x 2 + x 2 - 0)) - (x 0 + x 2 - x 2) * ((x 1 + x 0 - x 1) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 4) * (x 2 + x 0 - x 2)) + (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 1) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 4) * (x 2 + x 0 - x 2))) + (((-2 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 4) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 4) * (x 3 + x 2 - x 4)) - (x 0 + x 2 - x 2) * ((x 1 + x 0 - x 1) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 4) * (x 3 + x 0 - x 3)) + (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 1) * (x 3 + x 2 - x 4) - (x 1 + x 2 - x 4) * (x 3 + x 0 - x 3))) + 0))))))
    ring

#print axioms Erdos132.TenEightTerminal.impossible229

def pat243 : Colouring 5 5 := ![![0,0,1,2,3],![0,0,2,4,3],![1,2,0,0,0],![2,4,0,0,0],![3,3,0,0,0]]

theorem impossible243 : ¬Realizable pat243 := by
  rintro ⟨p,x,pi,xi,edge⟩
  have hits : ∀c : Fin 5,∃i j : Fin 5,i<j ∧ pat243 i j=c := by decide +kernel
  have positive (i : Fin 5) : x i≠0 := colour_ne_zero p pi pat243 x edge hits i
  have diff (i j : Fin 5) (h : i≠j) : x i-x j≠0 := sub_ne_zero.mpr (xi.ne h)
  apply excludes_pattern p pat243 x edge [(((-1 : ℝ)),⟨0,![1,2,3],![1,2,3]⟩),(((1 : ℝ)),⟨0,![1,2,4],![1,2,4]⟩),(((-1 : ℝ)),⟨0,![1,3,4],![1,3,4]⟩),(((-1 : ℝ)),⟨0,![2,3,4],![2,3,4]⟩),(((1 : ℝ)),⟨1,![2,3,4],![2,3,4]⟩),(((-2 : ℝ)),⟨0,![1,2,3],![1,3,4]⟩),(((2 : ℝ)),⟨0,![1,2,3],![2,3,4]⟩)] (lhs := (4 : ℝ) * (x 0) * (x 0 - x 3) * (x 1 - x 4))
  · exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (positive 0)) (diff 0 3 (by decide))) (diff 1 4 (by decide)))
  · change (4 : ℝ) * (x 0) * (x 0 - x 3) * (x 1 - x 4) = (((-1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 0) * (x 2 + x 1 - x 0)) - (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 0) * (x 2 + x 0 - x 4)) + (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 1 - x 0) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 4))) + (((1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 0) * (x 3 + x 1 - x 0)) - (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 0) * (x 3 + x 0 - x 3)) + (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 2) * (x 3 + x 1 - x 0) - (x 1 + x 1 - 0) * (x 3 + x 0 - x 3))) + (((-1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 0) * (x 3 + x 2 - x 0)) - (x 0 + x 2 - x 4) * ((x 2 + x 0 - x 4) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 0) * (x 3 + x 0 - x 3)) + (x 0 + x 3 - x 3) * ((x 2 + x 0 - x 4) * (x 3 + x 2 - x 0) - (x 2 + x 2 - 0) * (x 3 + x 0 - x 3))) + (((-1 : ℝ)) * ((x 1 + x 1 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 0) * (x 3 + x 2 - x 0)) - (x 1 + x 2 - x 0) * ((x 2 + x 1 - x 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 0) * (x 3 + x 1 - x 0)) + (x 1 + x 3 - x 0) * ((x 2 + x 1 - x 0) * (x 3 + x 2 - x 0) - (x 2 + x 2 - 0) * (x 3 + x 1 - x 0))) + (((1 : ℝ)) * ((x 2 + x 2 - 0) * ((x 4 + x 4 - 0) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 0) * (x 3 + x 4 - x 0)) - (x 2 + x 4 - x 0) * ((x 4 + x 2 - x 0) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 0) * (x 3 + x 2 - x 0)) + (x 2 + x 3 - x 0) * ((x 4 + x 2 - x 0) * (x 3 + x 4 - x 0) - (x 4 + x 4 - 0) * (x 3 + x 2 - x 0))) + (((-2 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 0) * (x 2 + x 3 - x 0) - (x 1 + x 3 - x 0) * (x 2 + x 2 - 0)) - (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 3 - x 0) - (x 1 + x 3 - x 0) * (x 2 + x 0 - x 4)) + (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 0) * (x 2 + x 0 - x 4))) + (((2 : ℝ)) * ((x 0 + x 1 - x 2) * ((x 1 + x 2 - x 0) * (x 2 + x 3 - x 0) - (x 1 + x 3 - x 0) * (x 2 + x 2 - 0)) - (x 0 + x 2 - x 4) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 0) - (x 1 + x 3 - x 0) * (x 2 + x 1 - x 0)) + (x 0 + x 3 - x 3) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 0) * (x 2 + x 1 - x 0))) + 0)))))))
    ring

#print axioms Erdos132.TenEightTerminal.impossible243

def pat251 : Colouring 5 5 := ![![0,0,1,2,3],![0,0,2,4,4],![1,2,0,1,3],![2,4,1,0,4],![3,4,3,4,0]]

theorem impossible251 : ¬Realizable pat251 := by
  rintro ⟨p,x,pi,xi,edge⟩
  have hits : ∀c : Fin 5,∃i j : Fin 5,i<j ∧ pat251 i j=c := by decide +kernel
  have positive (i : Fin 5) : x i≠0 := colour_ne_zero p pi pat251 x edge hits i
  have diff (i j : Fin 5) (h : i≠j) : x i-x j≠0 := sub_ne_zero.mpr (xi.ne h)
  apply excludes_pattern p pat251 x edge [(((-1 : ℝ)),⟨0,![1,2,3],![1,2,3]⟩),(((1 : ℝ)),⟨0,![1,2,4],![1,2,4]⟩),(((-1 : ℝ)),⟨0,![1,3,4],![1,3,4]⟩),(((-1 : ℝ)),⟨0,![2,3,4],![2,3,4]⟩),(((1 : ℝ)),⟨1,![2,3,4],![2,3,4]⟩),(((-2 : ℝ)),⟨0,![1,2,3],![1,3,4]⟩),(((2 : ℝ)),⟨0,![1,2,3],![2,3,4]⟩)] (lhs := (4 : ℝ) * (x 4) * (x 0 - x 1) * (x 1 - x 3))
  · exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (positive 4)) (diff 0 1 (by decide))) (diff 1 3 (by decide)))
  · change (4 : ℝ) * (x 4) * (x 0 - x 1) * (x 1 - x 3) = (((-1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 1) * (x 2 + x 1 - x 1)) - (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 1) * (x 2 + x 0 - x 4)) + (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 1 - x 1) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 4))) + (((1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 3) * (x 3 + x 1 - x 3)) - (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 3) * (x 3 + x 0 - x 4)) + (x 0 + x 3 - x 4) * ((x 1 + x 0 - x 2) * (x 3 + x 1 - x 3) - (x 1 + x 1 - 0) * (x 3 + x 0 - x 4))) + (((-1 : ℝ)) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 2 - x 4)) - (x 0 + x 2 - x 4) * ((x 2 + x 0 - x 4) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 0 - x 4)) + (x 0 + x 3 - x 4) * ((x 2 + x 0 - x 4) * (x 3 + x 2 - x 4) - (x 2 + x 2 - 0) * (x 3 + x 0 - x 4))) + (((-1 : ℝ)) * ((x 1 + x 1 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 2 - x 4)) - (x 1 + x 2 - x 1) * ((x 2 + x 1 - x 1) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 1 - x 3)) + (x 1 + x 3 - x 3) * ((x 2 + x 1 - x 1) * (x 3 + x 2 - x 4) - (x 2 + x 2 - 0) * (x 3 + x 1 - x 3))) + (((1 : ℝ)) * ((x 2 + x 2 - 0) * ((x 4 + x 4 - 0) * (x 4 + x 4 - 0) - (x 4 + x 4 - x 4) * (x 4 + x 4 - x 4)) - (x 2 + x 4 - x 1) * ((x 4 + x 2 - x 1) * (x 4 + x 4 - 0) - (x 4 + x 4 - x 4) * (x 4 + x 2 - x 3)) + (x 2 + x 4 - x 3) * ((x 4 + x 2 - x 1) * (x 4 + x 4 - x 4) - (x 4 + x 4 - 0) * (x 4 + x 2 - x 3))) + (((-2 : ℝ)) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 1) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 2 - 0)) - (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 0 - x 4)) + (x 0 + x 3 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 1) * (x 2 + x 0 - x 4))) + (((2 : ℝ)) * ((x 0 + x 1 - x 2) * ((x 1 + x 2 - x 1) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 2 - 0)) - (x 0 + x 2 - x 4) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 1 - x 1)) + (x 0 + x 3 - x 4) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 1) * (x 2 + x 1 - x 1))) + 0)))))))
    ring

#print axioms Erdos132.TenEightTerminal.impossible251

private def embed {m n : Nat} (a : Colouring m 5) (b : Colouring n 5)
    (v : Fin m → Fin n) (h : Fin 5 → Fin 5) (vi : ∀i j,v i=v j → i=j) (hi : ∀i j,h i=h j → i=j)
    (agree : ∀i j,i≠j → label b (v i) (v j)=h (label a i j)) : Embedding a b :=
  ⟨⟨v,fun {_ _} eq => vi _ _ eq⟩,⟨h,fun {_ _} eq => hi _ _ eq⟩,agree⟩

def word0 : Colouring 10 5 := ![![0,0,1,2,0,0,3,1,1,2],![0,0,0,1,0,2,1,2,4,0],![1,0,0,3,2,3,2,1,4,0],![2,1,3,0,0,3,1,2,2,4],![0,0,2,0,0,1,2,3,4,1],![0,2,3,3,1,0,2,2,0,1],![3,1,2,1,2,2,0,2,0,4],![1,2,1,2,3,2,2,0,1,0],![1,4,4,2,4,0,0,1,0,3],![2,0,0,4,1,1,4,0,3,0]]
theorem word0_impossible : ¬Realizable word0 :=
  forbidden_subpattern (embed pat243 word0 ![0,8,6,1,3] ![1,3,0,2,4] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible243
#print axioms Erdos132.TenEightTerminal.word0_impossible

def word1 : Colouring 10 5 := ![![0,0,1,2,0,0,3,1,1,2],![0,0,0,1,0,2,1,2,2,0],![1,0,0,3,2,3,2,1,1,0],![2,1,3,0,0,3,1,2,0,4],![0,0,2,0,0,1,2,3,0,1],![0,2,3,3,1,0,2,2,4,1],![3,1,2,1,2,2,0,2,0,4],![1,2,1,2,3,2,2,0,4,0],![1,2,1,0,0,4,0,4,0,3],![2,0,0,4,1,1,4,0,3,0]]
theorem word1_impossible : ¬Realizable word1 :=
  forbidden_subpattern (embed pat251 word1 ![5,4,7,3,8] ![1,2,3,4,0] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible251
#print axioms Erdos132.TenEightTerminal.word1_impossible

def word2 : Colouring 10 5 := ![![0,0,1,2,0,0,3,1,2,1],![0,0,0,1,0,2,1,2,0,3],![1,0,0,3,2,3,2,1,0,4],![2,1,3,0,0,3,1,2,4,2],![0,0,2,0,0,1,2,3,1,4],![0,2,3,3,1,0,2,2,1,0],![3,1,2,1,2,2,0,2,4,0],![1,2,1,2,3,2,2,0,0,1],![2,0,0,4,1,1,4,0,0,3],![1,3,4,2,4,0,0,1,3,0]]
theorem word2_impossible : ¬Realizable word2 :=
  forbidden_subpattern (embed pat215 word2 ![2,3,6,8,1] ![3,2,0,1,4] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible215
#print axioms Erdos132.TenEightTerminal.word2_impossible

def word3 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,0,3],![0,0,3,2,1,0,3,1,2,2],![1,3,0,1,0,2,3,2,1,0],![2,2,1,0,3,3,0,1,4,0],![0,1,0,3,0,3,2,2,4,1],![1,0,2,3,3,0,1,0,4,2],![2,3,3,0,2,1,0,0,0,1],![3,1,2,1,2,0,0,0,2,3],![0,2,1,4,4,4,0,2,0,1],![3,2,0,0,1,2,1,3,1,0]]
theorem word3_impossible : ¬Realizable word3 :=
  forbidden_subpattern (embed pat229 word3 ![3,8,1,2,6] ![4,2,1,0,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word3_impossible

def word4 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,2,3],![0,0,3,2,1,0,3,1,4,2],![1,3,0,1,0,2,3,2,4,0],![2,2,1,0,3,3,0,1,1,0],![0,1,0,3,0,3,2,2,0,1],![1,0,2,3,3,0,1,0,2,2],![2,3,3,0,2,1,0,0,4,1],![3,1,2,1,2,0,0,0,0,3],![2,4,4,1,0,2,4,0,0,1],![3,2,0,0,1,2,1,3,1,0]]
theorem word4_impossible : ¬Realizable word4 :=
  forbidden_subpattern (embed pat229 word4 ![2,8,3,4,5] ![4,1,0,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word4_impossible

def word5 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,0,4],![0,0,3,2,1,0,3,1,2,1],![1,3,0,1,0,2,3,2,1,2],![2,2,1,0,3,3,0,1,4,2],![0,1,0,3,0,3,2,2,4,0],![1,0,2,3,3,0,1,0,4,1],![2,3,3,0,2,1,0,0,0,0],![3,1,2,1,2,0,0,0,2,4],![0,2,1,4,4,4,0,2,0,1],![4,1,2,2,0,1,0,4,1,0]]
theorem word5_impossible : ¬Realizable word5 :=
  forbidden_subpattern (embed pat229 word5 ![3,8,1,2,6] ![4,2,1,0,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word5_impossible

def word6 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,2,4],![0,0,3,2,1,0,3,1,4,1],![1,3,0,1,0,2,3,2,4,2],![2,2,1,0,3,3,0,1,1,2],![0,1,0,3,0,3,2,2,0,0],![1,0,2,3,3,0,1,0,2,1],![2,3,3,0,2,1,0,0,4,0],![3,1,2,1,2,0,0,0,0,4],![2,4,4,1,0,2,4,0,0,1],![4,1,2,2,0,1,0,4,1,0]]
theorem word6_impossible : ¬Realizable word6 :=
  forbidden_subpattern (embed pat229 word6 ![2,8,3,4,5] ![4,1,0,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word6_impossible

def word7 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,0,3],![0,0,3,2,1,0,3,1,4,2],![1,3,0,1,0,2,3,2,4,0],![2,2,1,0,3,3,0,1,0,0],![0,1,0,3,0,3,2,2,2,1],![1,0,2,3,3,0,1,0,1,2],![2,3,3,0,2,1,0,0,4,1],![3,1,2,1,2,0,0,0,1,3],![0,4,4,0,2,1,4,1,0,2],![3,2,0,0,1,2,1,3,2,0]]
theorem word7_impossible : ¬Realizable word7 :=
  forbidden_subpattern (embed pat229 word7 ![6,8,3,4,5] ![4,0,2,1,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word7_impossible

def word8 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,1,3],![0,0,3,2,1,0,3,1,1,2],![1,3,0,1,0,2,3,2,0,0],![2,2,1,0,3,3,0,1,4,0],![0,1,0,3,0,3,2,2,4,1],![1,0,2,3,3,0,1,0,4,2],![2,3,3,0,2,1,0,0,2,1],![3,1,2,1,2,0,0,0,0,3],![1,1,0,4,4,4,2,0,0,2],![3,2,0,0,1,2,1,3,2,0]]
theorem word8_impossible : ¬Realizable word8 :=
  forbidden_subpattern (embed pat229 word8 ![4,8,1,2,6] ![4,1,0,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word8_impossible

def word9 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,0,4],![0,0,3,2,1,0,3,1,4,1],![1,3,0,1,0,2,3,2,4,2],![2,2,1,0,3,3,0,1,0,2],![0,1,0,3,0,3,2,2,2,0],![1,0,2,3,3,0,1,0,1,1],![2,3,3,0,2,1,0,0,4,0],![3,1,2,1,2,0,0,0,1,4],![0,4,4,0,2,1,4,1,0,2],![4,1,2,2,0,1,0,4,2,0]]
theorem word9_impossible : ¬Realizable word9 :=
  forbidden_subpattern (embed pat229 word9 ![6,8,3,4,5] ![4,0,2,1,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word9_impossible

def word10 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,1,4],![0,0,3,2,1,0,3,1,1,1],![1,3,0,1,0,2,3,2,0,2],![2,2,1,0,3,3,0,1,4,2],![0,1,0,3,0,3,2,2,4,0],![1,0,2,3,3,0,1,0,4,1],![2,3,3,0,2,1,0,0,2,0],![3,1,2,1,2,0,0,0,0,4],![1,1,0,4,4,4,2,0,0,2],![4,1,2,2,0,1,0,4,2,0]]
theorem word10_impossible : ¬Realizable word10 :=
  forbidden_subpattern (embed pat229 word10 ![4,8,1,2,6] ![4,1,0,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word10_impossible

def word11 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,1,3],![0,0,3,2,1,0,3,1,4,2],![1,3,0,1,0,2,3,2,4,0],![2,2,1,0,3,3,0,1,2,0],![0,1,0,3,0,3,2,2,1,1],![1,0,2,3,3,0,1,0,0,2],![2,3,3,0,2,1,0,0,4,1],![3,1,2,1,2,0,0,0,2,3],![1,4,4,2,1,0,4,2,0,0],![3,2,0,0,1,2,1,3,0,0]]
theorem word11_impossible : ¬Realizable word11 :=
  forbidden_subpattern (embed pat229 word11 ![1,8,3,4,5] ![4,2,1,0,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word11_impossible

def word12 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,2,3],![0,0,3,2,1,0,3,1,0,2],![1,3,0,1,0,2,3,2,2,0],![2,2,1,0,3,3,0,1,4,0],![0,1,0,3,0,3,2,2,4,1],![1,0,2,3,3,0,1,0,4,2],![2,3,3,0,2,1,0,0,1,1],![3,1,2,1,2,0,0,0,1,3],![2,0,2,4,4,4,1,1,0,0],![3,2,0,0,1,2,1,3,0,0]]
theorem word12_impossible : ¬Realizable word12 :=
  forbidden_subpattern (embed pat229 word12 ![5,8,1,2,6] ![4,0,2,1,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word12_impossible

def word13 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,1,4],![0,0,3,2,1,0,3,1,4,1],![1,3,0,1,0,2,3,2,4,2],![2,2,1,0,3,3,0,1,2,2],![0,1,0,3,0,3,2,2,1,0],![1,0,2,3,3,0,1,0,0,1],![2,3,3,0,2,1,0,0,4,0],![3,1,2,1,2,0,0,0,2,4],![1,4,4,2,1,0,4,2,0,0],![4,1,2,2,0,1,0,4,0,0]]
theorem word13_impossible : ¬Realizable word13 :=
  forbidden_subpattern (embed pat229 word13 ![1,8,3,4,5] ![4,2,1,0,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word13_impossible

def word14 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,2,4],![0,0,3,2,1,0,3,1,0,1],![1,3,0,1,0,2,3,2,2,2],![2,2,1,0,3,3,0,1,4,2],![0,1,0,3,0,3,2,2,4,0],![1,0,2,3,3,0,1,0,4,1],![2,3,3,0,2,1,0,0,1,0],![3,1,2,1,2,0,0,0,1,4],![2,0,2,4,4,4,1,1,0,0],![4,1,2,2,0,1,0,4,0,0]]
theorem word14_impossible : ¬Realizable word14 :=
  forbidden_subpattern (embed pat229 word14 ![5,8,1,2,6] ![4,0,2,1,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word14_impossible

def word15 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,3,4],![0,0,3,2,1,0,3,1,2,0],![1,3,0,1,0,2,3,2,0,1],![2,2,1,0,3,3,0,1,0,0],![0,1,0,3,0,3,2,2,1,1],![1,0,2,3,3,0,1,0,2,2],![2,3,3,0,2,1,0,0,1,2],![3,1,2,1,2,0,0,0,3,4],![3,2,0,0,1,2,1,3,0,4],![4,0,1,0,1,2,2,4,4,0]]
theorem word15_impossible : ¬Realizable word15 :=
  forbidden_subpattern (embed pat229 word15 ![0,9,1,2,6] ![4,0,1,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word15_impossible

def word16 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,3,4],![0,0,3,2,1,0,3,1,2,1],![1,3,0,1,0,2,3,2,0,2],![2,2,1,0,3,3,0,1,0,2],![0,1,0,3,0,3,2,2,1,0],![1,0,2,3,3,0,1,0,2,1],![2,3,3,0,2,1,0,0,1,0],![3,1,2,1,2,0,0,0,3,4],![3,2,0,0,1,2,1,3,0,4],![4,1,2,2,0,1,0,4,4,0]]
theorem word16_impossible : ¬Realizable word16 :=
  forbidden_subpattern (embed pat229 word16 ![0,9,3,4,5] ![4,2,0,1,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word16_impossible

def word17 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,3,4],![0,0,3,2,1,0,3,1,2,2],![1,3,0,1,0,2,3,2,0,0],![2,2,1,0,3,3,0,1,0,1],![0,1,0,3,0,3,2,2,1,2],![1,0,2,3,3,0,1,0,2,0],![2,3,3,0,2,1,0,0,1,1],![3,1,2,1,2,0,0,0,3,4],![3,2,0,0,1,2,1,3,0,4],![4,2,0,1,2,0,1,4,4,0]]
theorem word17_impossible : ¬Realizable word17 :=
  forbidden_subpattern (embed pat229 word17 ![7,9,3,4,5] ![4,1,2,0,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word17_impossible

def word18 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,4,4],![0,0,3,2,1,0,3,1,0,1],![1,3,0,1,0,2,3,2,1,2],![2,2,1,0,3,3,0,1,0,2],![0,1,0,3,0,3,2,2,1,0],![1,0,2,3,3,0,1,0,2,1],![2,3,3,0,2,1,0,0,2,0],![3,1,2,1,2,0,0,0,4,4],![4,0,1,0,1,2,2,4,0,3],![4,1,2,2,0,1,0,4,3,0]]
theorem word18_impossible : ¬Realizable word18 :=
  forbidden_subpattern (embed pat229 word18 ![0,8,1,2,6] ![4,0,1,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word18_impossible

def word19 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,4,4],![0,0,3,2,1,0,3,1,0,2],![1,3,0,1,0,2,3,2,1,0],![2,2,1,0,3,3,0,1,0,1],![0,1,0,3,0,3,2,2,1,2],![1,0,2,3,3,0,1,0,2,0],![2,3,3,0,2,1,0,0,2,1],![3,1,2,1,2,0,0,0,4,4],![4,0,1,0,1,2,2,4,0,3],![4,2,0,1,2,0,1,4,3,0]]
theorem word19_impossible : ¬Realizable word19 :=
  forbidden_subpattern (embed pat229 word19 ![0,8,1,2,6] ![4,0,1,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word19_impossible

def word20 : Colouring 10 5 := ![![0,0,1,2,0,1,2,3,4,4],![0,0,3,2,1,0,3,1,1,2],![1,3,0,1,0,2,3,2,2,0],![2,2,1,0,3,3,0,1,2,1],![0,1,0,3,0,3,2,2,0,2],![1,0,2,3,3,0,1,0,1,0],![2,3,3,0,2,1,0,0,0,1],![3,1,2,1,2,0,0,0,4,4],![4,1,2,2,0,1,0,4,0,3],![4,2,0,1,2,0,1,4,3,0]]
theorem word20_impossible : ¬Realizable word20 :=
  forbidden_subpattern (embed pat229 word20 ![0,8,3,4,5] ![4,2,0,1,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible229
#print axioms Erdos132.TenEightTerminal.word20_impossible

end Erdos132.TenEightTerminal

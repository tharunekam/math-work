import HexagonDiameterArithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos132.HexagonDiameter

def squared (x y : ℝ) (u : Point) : ℝ := (x-u.1)^2+3*(y-u.2)^2

private theorem difference {x y : ℝ} {u v : Point} (same : squared x y u=squared x y v) :
    (2*((v.1 : ℝ)-u.1))*x + (6*((v.2 : ℝ)-u.2))*y = (norm v : ℝ)-norm u := by
  unfold squared at same
  simp only [norm,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  nlinarith [same]

private theorem xa {x y : ℝ} {u v w : Point} (first : squared x y u=squared x y v)
    (second : squared x y u=squared x y w) : (determinant u v w : ℝ)*x=xNumerator u v w := by
  have h := difference first
  have g := difference second
  simp only [determinant,xNumerator,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination (6*((w.2 : ℝ)-u.2))*h-(6*((v.2 : ℝ)-u.2))*g

private theorem ya {x y : ℝ} {u v w : Point} (first : squared x y u=squared x y v)
    (second : squared x y u=squared x y w) : (determinant u v w : ℝ)*y=yNumerator u v w := by
  have h := difference first
  have g := difference second
  simp only [determinant,yNumerator,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination (2*((v.1 : ℝ)-u.1))*g-(2*((w.1 : ℝ)-u.1))*h

/-- An arbitrary real centre cannot have three diameter-radius spokes to the
    central point and six vertices. This includes each collinear old triple. -/
theorem not_three (x y : ℝ) (i j k : Fin 7) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : squared x y (loc i)=16) (b : squared x y (loc j)=16)
    (c : squared x y (loc k)=16) : False := by
  have hx := xa (a.trans b.symm) (a.trans c.symm)
  have hy := ya (a.trans b.symm) (a.trans c.symm)
  have hz : (test (loc i) (loc j) (loc k) : ℝ)=0 := by
    simp only [test,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,←hx,←hy]
    calc
      _ = (determinant (loc i) (loc j) (loc k) : ℝ)^2 * (squared x y (loc i)-16) := by
        unfold squared
        ring
      _ = 0 := by rw [a,sub_self,mul_zero]
  exact all_triples i j k ij ik jk (Int.cast_inj.mp hz)

end Erdos132.HexagonDiameter
#print axioms Erdos132.HexagonDiameter.not_three

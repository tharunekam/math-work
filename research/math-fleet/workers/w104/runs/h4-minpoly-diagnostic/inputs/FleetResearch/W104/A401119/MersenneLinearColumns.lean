module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Two

@[expose] public section
namespace A401119.MersenneLinearColumns
open Matrix Finset
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {m : ℕ} [NeZero m]

def column (z : K) (j : Fin m) : K := z^(2^j.val)
def dickson (a : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (a (j-i))^(2^i.val)
def linearized (a : Fin m → K) (z : K) : K := ∑ h, a h * column z h

theorem frobenius_rotate (hc : Fintype.card K=2^m) (z : K) (h i : Fin m) :
    (column z h)^(2^i.val) = column z (h+i) := by
  unfold column
  rw [← pow_mul, ← pow_add, Fin.val_add_eq_ite]
  split_ifs with hw
  · have he : h.val+i.val = m+(h.val+i.val-m) := by omega
    conv_lhs => rw [he, pow_add, pow_mul, ← hc, FiniteField.pow_card]
  · rfl

theorem dickson_mul_column (hc : Fintype.card K=2^m) (a : Fin m → K) (z : K) :
    dickson a *ᵥ column z = column (linearized a z) := by
  funext i
  change (∑ j : Fin m, (a (j-i))^(2^i.val)*column z j) =
      (∑ h : Fin m, a h * column z h)^(2^i.val)
  rw [sum_pow_char_pow _ 2 i.val]
  symm
  apply Fintype.sum_equiv (Equiv.addRight i)
  intro h
  change (a h * column z h)^(2^i.val) =
    (a (h+i-i))^(2^i.val)*column z (h+i)
  rw [add_sub_cancel_right, mul_pow, frobenius_rotate hc]

theorem slope_root (hc : Fintype.card K=2^m) (a : Fin m → K) (z y : K) (hz : z≠0)
    (hy : linearized a z=y*z) :
    (dickson a + diagonal (column y)).det = 0 := by
  classical
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v:=column z)
      (i:=(0:Fin m)) _ (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hz))
  rw [Matrix.add_mulVec, dickson_mul_column hc, hy]
  funext i
  change column (y*z) i+(diagonal (column y)*ᵥcolumn z) i=0
  rw [Matrix.mulVec_diagonal]
  simp only [column, mul_pow, CharTwo.add_self_eq_zero]

#print axioms frobenius_rotate
#print axioms dickson_mul_column
#print axioms slope_root
end A401119.MersenneLinearColumns

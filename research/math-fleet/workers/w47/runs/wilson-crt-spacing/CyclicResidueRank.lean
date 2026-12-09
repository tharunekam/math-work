import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace WilsonCRT

/-- If a rational kernel factors through fewer than m coordinates and has
unit diagonal on an ordered sequence, a forward off-diagonal entry survives. -/
theorem forward_of_factor_width {m : ℕ} {F : Type*} [Fintype F]
    (X : Matrix (Fin m) F ℚ) (Y : Matrix F (Fin m) ℚ)
    (long : Fintype.card F<m) (diag : ∀ i, (X*Y) i i=1) :
    ∃ i j : Fin m, i<j ∧ (X*Y) i j≠0 := by
  classical
  by_contra! vanish
  have triangular : (X*Y).IsLowerTriangular := by
    intro i j hij
    exact vanish i j hij
  have det : (X*Y).det=1 := by rw [Matrix.det_of_isLowerTriangular _ triangular]; simp [diag]
  have unit : IsUnit (X*Y) := (Matrix.isUnit_iff_isUnit_det _).2 (det.symm ▸ isUnit_one)
  have full : (X*Y).rank=m := by simpa using Matrix.rank_of_isUnit (X*Y) unit
  have small := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  omega

/-- One cyclic-coordinate kernel, with the distinguished coordinate zero. -/
def stepEntry {n : ℕ} (next : Fin (n+1) → Fin (n+1)) (x y : Fin (n+1)) : ℚ :=
  (if y=x then 1 else 0) - (if y=next x then 1 else 0)

def pivotColumn {n : ℕ} (i : Fin n) (y : Fin (n+1)) : ℚ :=
  (if i.succ=y then 1 else 0) - (if y=0 then 1 else 0)

/-- The zero row sum realizes p residue coordinates using p−1 features. -/
theorem entry_expansion {n : ℕ} (next : Fin (n+1) → Fin (n+1)) (x y : Fin (n+1)) :
    stepEntry next x y = ∑ i : Fin n, stepEntry next x i.succ * pivotColumn i y := by
  classical
  refine Fin.cases ?_ (fun j => ?_) y
  · have zero : (∑ j : Fin (n+1), stepEntry next x j)=0 := by
      simp [stepEntry, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ] at zero
    calc
      stepEntry next x 0 = -(∑ i : Fin n, stepEntry next x i.succ) := by linarith
      _ = ∑ i : Fin n, stepEntry next x i.succ * pivotColumn i 0 := by simp [pivotColumn]
  · simp [pivotColumn, mul_ite]

theorem product_step_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (next : (i : ι) → Fin (k i+1) → Fin (k i+1))
    (x y : (i : ι) → Fin (k i+1)) :
    (∏ i, stepEntry (next i) (x i) (y i)) =
      ∑ f : (i : ι) → Fin (k i),
        (∏ i, stepEntry (next i) (x i) (f i).succ) * ∏ i, pivotColumn (f i) (y i) := by
  classical
  calc
    _ = ∏ i, ∑ t : Fin (k i), stepEntry (next i) (x i) t.succ * pivotColumn t (y i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact entry_expansion (next i) (x i) (y i)
    _ = ∑ f : (i : ι) → Fin (k i), ∏ i, stepEntry (next i) (x i) (f i).succ *
        pivotColumn (f i) (y i) := Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.prod_mul_distrib

/-- More than ∏(pᵢ−1) ordered residue tuples force a forward difference which
is zero or the specified successor in every coordinate, with its sign consistent.
For each modulus pᵢ take kᵢ=pᵢ−1 and next x=x+1. -/
theorem forward_product_step {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (k : ι → ℕ) (next : (i : ι) → Fin (k i+1) → Fin (k i+1))
    (fixedFree : ∀ i x, next i x≠x)
    (v : Fin m → (i : ι) → Fin (k i+1)) (long : (∏ i, k i)<m) :
    ∃ a b : Fin m, a<b ∧ ∀ i, v b i=v a i ∨ v b i=next i (v a i) := by
  classical
  let X : Matrix (Fin m) ((i : ι) → Fin (k i)) ℚ :=
    Matrix.of fun a f => ∏ i, stepEntry (next i) (v a i) (f i).succ
  let Y : Matrix ((i : ι) → Fin (k i)) (Fin m) ℚ :=
    Matrix.of fun f b => ∏ i, pivotColumn (f i) (v b i)
  have entry (a b : Fin m) : (X*Y) a b = ∏ i, stepEntry (next i) (v a i) (v b i) := by
    simpa only [X,Y,Matrix.mul_apply,Matrix.of_apply] using
      (product_step_expansion k next (v a) (v b)).symm
  have diag (a : Fin m) : (X*Y) a a=1 := by
    rw [entry]
    apply Finset.prod_eq_one
    intro i _
    simp [stepEntry, Ne.symm (fixedFree i (v a i))]
  have bound : Fintype.card ((i : ι) → Fin (k i))<m := by
    simpa [Fintype.card_pi] using long
  obtain ⟨a,b,hab,good⟩ := forward_of_factor_width X Y bound diag
  refine ⟨a,b,hab,?_⟩
  intro i
  by_contra! bad
  have zero : stepEntry (next i) (v a i) (v b i)=0 := by simp [stepEntry,bad.1,bad.2]
  rw [entry] at good
  exact good (Finset.prod_eq_zero (Finset.mem_univ i) zero)

theorem cyclic_step_fixed_free {k : ℕ} (hk : 0<k) (x : Fin (k+1)) : x+1≠x := by
  intro fixed
  have one : (1 : Fin (k+1))=0 :=
    add_left_cancel (show x+1=x+0 by simpa using fixed)
  have reduced := congrArg Fin.val one
  change 1%(k+1) = 0 at reduced
  rw [Nat.mod_eq_of_lt (by omega : 1<k+1)] at reduced
  omega

theorem forward_cyclic_residues {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (k : ι → ℕ) (positive : ∀ i, 0<k i) (v : Fin m → (i : ι) → Fin (k i+1))
    (long : (∏ i, k i)<m) :
    ∃ a b : Fin m, a<b ∧ ∀ i, v b i=v a i ∨ v b i=v a i+1 :=
  forward_product_step k (fun _ x => x+1) (fun i x => cyclic_step_fixed_free (positive i) x) v long

#print axioms forward_of_factor_width
#print axioms entry_expansion
#print axioms product_step_expansion
#print axioms forward_product_step
#print axioms forward_cyclic_residues
end WilsonCRT

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace WilsonCRT

/-- If a rational kernel factors through fewer than m coordinates and has
unit diagonal on an ordered sequence, a forward off-diagonal entry survives. -/
theorem forward_of_factor_width {m : ℕ} {F : Type*} [Fintype F]
    (X : Matrix (Fin m) F ℚ) (Y : Matrix F (Fin m) ℚ)
    (long : Fintype.card F < m) (diag : ∀ i, (X*Y) i i=1) :
    ∃ i j : Fin m, i < j ∧ (X*Y) i j ≠ 0 := by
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

/-- The difference matrix of a cyclic step factors through n columns on
n+1 coordinates. All auxiliary values are local to this factorization. -/
theorem cyclic_entry_factorization {n : ℕ} (next : Fin (n+1) → Fin (n+1)) :
    ∃ E : Fin (n+1) → Fin (n+1) → ℚ, ∃ C : Fin n → Fin (n+1) → ℚ,
      (∀ x y, E x y = (if y=x then 1 else 0) - (if y=next x then 1 else 0)) ∧
      (∀ x y, E x y = ∑ i : Fin n,E x i.succ * C i y) := by
  classical
  let E (x y : Fin (n+1)) : ℚ := (if y=x then 1 else 0) - (if y=next x then 1 else 0)
  let C (i : Fin n) (y : Fin (n+1)) : ℚ := (if i.succ=y then 1 else 0) - (if y=0 then 1 else 0)
  refine ⟨E,C,fun _ _ => rfl,?_⟩
  intro x y
  refine Fin.cases ?_ (fun j => ?_) y
  · have zero : (∑ j : Fin (n+1), E x j)=0 := by
      simp [E, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ] at zero
    calc
      E x 0 = -(∑ i : Fin n,E x i.succ) := by linarith
      _ = ∑ i : Fin n,E x i.succ * C i 0 := by simp [C]
  · simp [C,mul_ite]

/-- More than ∏(pᵢ−1) ordered residue tuples force a forward difference which
is zero or the specified successor in every coordinate, with its sign consistent.
For each modulus pᵢ take kᵢ=pᵢ−1 and next x=x+1. -/
theorem forward_product_step {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (k : ι → ℕ) (next : (i : ι) → Fin (k i+1) → Fin (k i+1))
    (fixedFree : ∀ i x, next i x ≠ x)
    (v : Fin m → (i : ι) → Fin (k i+1)) (long : (∏ i, k i) < m) :
    ∃ a b : Fin m, a < b ∧ ∀ i, v b i=v a i ∨ v b i=next i (v a i) := by
  classical
  choose E P entryFormula expansion using fun i => cyclic_entry_factorization (next i)
  have product (x y : (i : ι) → Fin (k i+1)) :
      (∏ i,E i (x i) (y i)) = ∑ f : (i : ι) → Fin (k i),
        (∏ i,E i (x i) (f i).succ) * ∏ i,P i (f i) (y i) := by
    calc
      _ = ∏ i,∑ t : Fin (k i),E i (x i) t.succ * P i t (y i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact expansion i (x i) (y i)
      _ = ∑ f : (i : ι) → Fin (k i), ∏ i,E i (x i) (f i).succ * P i (f i) (y i) :=
        Fintype.prod_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        exact Finset.prod_mul_distrib
  let X : Matrix (Fin m) ((i : ι) → Fin (k i)) ℚ :=
    Matrix.of fun a f => ∏ i, E i (v a i) (f i).succ
  let Y : Matrix ((i : ι) → Fin (k i)) (Fin m) ℚ :=
    Matrix.of fun f b => ∏ i, P i (f i) (v b i)
  have entry (a b : Fin m) : (X*Y) a b = ∏ i, E i (v a i) (v b i) := by
    simpa only [X,Y,Matrix.mul_apply,Matrix.of_apply] using
      (product (v a) (v b)).symm
  have diag (a : Fin m) : (X*Y) a a=1 := by
    rw [entry]
    apply Finset.prod_eq_one
    intro i _
    simp [entryFormula, Ne.symm (fixedFree i (v a i))]
  have bound : Fintype.card ((i : ι) → Fin (k i)) < m := by
    simpa [Fintype.card_pi] using long
  obtain ⟨a,b,hab,good⟩ := forward_of_factor_width X Y bound diag
  refine ⟨a,b,hab,?_⟩
  intro i
  by_contra! bad
  have zero : E i (v a i) (v b i)=0 := by simp [entryFormula,bad.1,bad.2]
  rw [entry] at good
  exact good (Finset.prod_eq_zero (Finset.mem_univ i) zero)

theorem cyclic_step_fixed_free {k : ℕ} (hk : 0 < k) (x : Fin (k+1)) : x+1 ≠ x := by
  intro fixed
  have one : (1 : Fin (k+1))=0 :=
    add_left_cancel (show x+1=x+0 by simpa using fixed)
  have reduced := congrArg Fin.val one
  change 1%(k+1) = 0 at reduced
  rw [Nat.mod_eq_of_lt (by omega : 1 < k+1)] at reduced
  omega

theorem forward_cyclic_residues {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (k : ι → ℕ) (positive : ∀ i, 0 < k i) (v : Fin m → (i : ι) → Fin (k i+1))
    (long : (∏ i, k i) < m) :
    ∃ a b : Fin m, a < b ∧ ∀ i, v b i=v a i ∨ v b i=v a i+1 :=
  forward_product_step k (fun _ x => x+1) (fun i x => cyclic_step_fixed_free (positive i) x) v long

#print axioms forward_cyclic_residues
end WilsonCRT

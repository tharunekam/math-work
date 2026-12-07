import Mathlib

namespace Erdos132.ParityTreeExpansion

open Finset
open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Expand a comparison determinant by choosing one incidence row from each pair. -/
theorem expand (A B : Matrix ι ι R) :
    (A+B).det = ∑ s : Finset ι, (Matrix.det (s.piecewise A B : Matrix ι ι R)) :=
  Matrix.detRowAlternating.toMultilinearMap.map_add_univ A B

def scaled (w : ι → R) (B : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of (fun i j => w i * B i j)

theorem selected (s : Finset ι) (w : ι → R) (A B : Matrix ι ι R) :
    (Matrix.det (s.piecewise A (scaled w B) : Matrix ι ι R)) =
      (∏ i, if i ∈ s then 1 else w i) * (Matrix.det (s.piecewise A B : Matrix ι ι R)) := by
  let c (i : ι) := if i ∈ s then 1 else w i
  have eq : (s.piecewise A (scaled w B) : Matrix ι ι R) =
      Matrix.of (fun i j => c i * (s.piecewise A B i) j) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise,c,scaled,hi]
  rw [eq]
  exact Matrix.det_mul_column c (s.piecewise A B)

theorem weighted (w : ι → R) (A B : Matrix ι ι R) :
    (A+scaled w B).det = ∑ s : Finset ι,
      (∏ i, if i ∈ s then 1 else w i) * (Matrix.det (s.piecewise A B : Matrix ι ι R)) := by
  rw [expand]
  exact Finset.sum_congr rfl (fun s _ => selected s w A B)

/-- At a sign specialization the nonzero incidence minors all have the same parity. -/
theorem counted_parity {κ : Type*} [Fintype κ] (c : κ → ℤ)
    (tiny : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) :
    (∑ i, (c i : ZMod 2)) = ((Finset.univ.filter (fun i => c i ≠ 0)).card : ZMod 2) := by
  classical
  have compare (i : κ) : (c i : ZMod 2) = if c i ≠ 0 then 1 else 0 := by
    rcases tiny i with h | h | h <;> rw [h] <;> decide
  calc
    _ = ∑ i, if c i ≠ 0 then (1 : ZMod 2) else 0 := Finset.sum_congr rfl (fun i _ => compare i)
    _ = ∑ _i ∈ Finset.univ.filter (fun i => c i ≠ 0), (1 : ZMod 2) := by rw [Finset.sum_filter]
    _ = _ := by simp

/-- For any assignments of unit complex numbers to the row variables, the specialized
determinant is bounded by the actual number of nonzero signed tree minors. -/
theorem unit_bound (w : ι → ℂ) (unit : ∀ i, ‖w i‖ = 1) (A B : Matrix ι ι ℂ)
    (small : ∀ s : Finset ι, (Matrix.det (s.piecewise A B : Matrix ι ι ℂ)) = 0 ∨
      ‖(Matrix.det (s.piecewise A B : Matrix ι ι ℂ))‖ = 1) :
    ‖(A+scaled w B).det‖ ≤
      ((Finset.univ.filter (fun s : Finset ι => (Matrix.det (s.piecewise A B : Matrix ι ι ℂ)) ≠ 0)).card : ℝ) := by
  classical
  rw [weighted]
  apply (norm_sum_le _ _).trans
  have term (s : Finset ι) :
      ‖(∏ i, if i ∈ s then (1 : ℂ) else w i) * (Matrix.det (s.piecewise A B : Matrix ι ι ℂ))‖ =
      if (Matrix.det (s.piecewise A B : Matrix ι ι ℂ)) ≠ 0 then (1:ℝ) else 0 := by
    have p : ‖∏ i, if i ∈ s then (1:ℂ) else w i‖ = 1 := by
      rw [norm_prod]
      have all (i : ι) : ‖if i ∈ s then (1:ℂ) else w i‖ = 1 := by
        by_cases h : i ∈ s <;> simp [h,unit]
      simp [all]
    rw [norm_mul,p,one_mul]
    rcases small s with z | v
    · simp [z]
    · have nz : (Matrix.det (s.piecewise A B : Matrix ι ι ℂ)) ≠ 0 := by
        intro z; rw [z,norm_zero] at v; exact zero_ne_one v
      simp [nz,v]
  simp_rw [term]
  rw [←Finset.sum_filter]
  simp

#print axioms expand
#print axioms selected
#print axioms weighted
#print axioms counted_parity
#print axioms unit_bound

end Erdos132.ParityTreeExpansion

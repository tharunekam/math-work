module
prelude
public import IntegerHistogram

@[expose] public section
namespace Erdos41.SidonShiftGap
open IntegerHistogram

/-- On the active rows of a constant-modulus complex variable, the real
coordinate satisfies the exact elliptic moment inequality. All zero rows can
be dropped from these homogeneous sums. -/
theorem rounded {α : Type} (rows : List α) (x y : α → Int) (radius : Int)
    (constant : ∀ i ∈ rows, (x i)^2 + (y i)^2 = radius^2) :
    2 * radius^2 * (total x rows)^2 ≤
    total (fun i => (x i)^2 + (y i)^2) rows *
      (total (fun i => (x i)^2 + (y i)^2) rows +
       total (fun i => (x i)^2 - (y i)^2) rows) := by
  have h₁ : total (fun i => (x i)^2+(y i)^2) rows =
      radius^2 * total (fun _ => 1) rows := by
    induction rows with
    | nil => simp [total]
    | cons r rs ih =>
      have h := constant r (by simp)
      have htail : ∀ i ∈ rs, (x i)^2+(y i)^2=radius^2 := by
        intro i hi
        exact constant i (List.Mem.tail r hi)
      simp only [total,h,ih htail]
      grind
  have h₂ : total (fun i => (x i)^2+(y i)^2) rows +
      total (fun i => (x i)^2-(y i)^2) rows =
      2 * total (fun i => (x i)^2) rows := by
    clear h₁ constant
    induction rows with
    | nil => simp [total]
    | cons r rs ih =>
      simp only [total]
      omega
  rw [h₂,h₁]
  have cs := finite_cauchy x rows
  have p : 0 ≤ 2 * radius^2 := Int.mul_nonneg (by decide) (Int.sq_nonneg radius)
  have hp := Int.mul_le_mul_of_nonneg_left cs p
  grind

/-- The final fixed rational inequalities used at covariance 4/5. -/
theorem rational_constants :
    55*625 < 207*192 ∧
    4*(192^2)*(2^22) + 30*(192^2)*(2^20) + (192^2)*2^26 <
      (2^20)*(2^22) := by decide

end Erdos41.SidonShiftGap
#print axioms Erdos41.SidonShiftGap.rounded
#print axioms Erdos41.SidonShiftGap.rational_constants


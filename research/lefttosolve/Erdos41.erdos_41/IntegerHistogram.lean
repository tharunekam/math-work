module

prelude
public import Init.Data.Int.Pow
public import Init.Grind
public import Init.Grind.Ordered.Int
public import Init.GrindInstances.Ring.Int
public import Init.Omega

@[expose] public section

namespace Erdos41.IntegerHistogram

/-- Integer sum indexed by the rows of a finite histogram. -/
def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | i :: is => f i + total f is

private theorem residual {α : Type} (f : α → Int) (a : Int) (rows : List α) :
    0 ≤ total (fun _ => 1) rows*a^2 - 2*a*total f rows + total (fun i => (f i)^2) rows := by
  induction rows with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total]
    have expand (n q e a x : Int) :
        (1+n)*a^2-2*a*(x+q)+(x^2+e) = (n*a^2-2*a*q+e)+(a-x)^2 := by grind
    rw [expand]
    exact Int.add_nonneg ih (Int.sq_nonneg _)

/-- Integral Cauchy--Schwarz without division or a positive-length hypothesis. -/
theorem finite_cauchy {α : Type} (f : α → Int) (rows : List α) :
    (total f rows)^2 ≤ total (fun _ => 1) rows * total (fun i => (f i)^2) rows := by
  induction rows with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total]
    have expand (n q e x : Int) :
        (1+n)*(x^2+e)-(x+q)^2 = (n*e-q^2)+(n*x^2-2*x*q+e) := by grind
    have h := residual f (f i) is
    have hpos : 0 ≤ (1+total (fun _ => 1) is)*((f i)^2+total (fun j => (f j)^2) is) -
        (f i+total f is)^2 := by
      rw [expand]
      exact Int.add_nonneg (by omega) h
    omega

private theorem sum_three {α : Type} (x y z : α → Int) (rows : List α) :
    total (fun i => x i+y i+z i) rows = total x rows + total y rows + total z rows := by
  induction rows with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total,ih]
    omega

private theorem energy_three {α : Type} (x y z : α → Int) (rows : List α) :
    total (fun i => (x i+y i+z i)^2) rows =
      total (fun i => (x i)^2) rows + total (fun i => (y i)^2) rows +
      total (fun i => (z i)^2) rows + 2*(total (fun i => x i * y i) rows +
      total (fun i => y i * z i) rows + total (fun i => x i * z i) rows) := by
  induction rows with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total,ih]
    grind

/-- Three integer translates of common mass and energy obey the exact
denominator-free overlap inequality on their full common support. -/
theorem three_translate_overlap {α : Type} (rows : List α) (x y z : α → Int) (q E : Int)
    (hx : total x rows = q) (hy : total y rows = q) (hz : total z rows = q)
    (ex : total (fun i => (x i)^2) rows = E)
    (ey : total (fun i => (y i)^2) rows = E)
    (ez : total (fun i => (z i)^2) rows = E) :
    9*q^2 ≤ total (fun _ => 1) rows * (3*E + 2*(total (fun i => x i*y i) rows +
      total (fun i => y i*z i) rows + total (fun i => x i*z i) rows)) := by
  have h := finite_cauchy (fun i => x i+y i+z i) rows
  rw [sum_three,energy_three,hx,hy,hz,ex,ey,ez] at h
  grind

end Erdos41.IntegerHistogram
#print axioms Erdos41.IntegerHistogram.three_translate_overlap

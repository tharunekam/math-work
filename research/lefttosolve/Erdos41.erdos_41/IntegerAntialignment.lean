module

prelude
public import IntegerHistogram

@[expose] public section

namespace Erdos41.IntegerHistogram

private theorem row_identity {α : Type} (rows : List α) (a : Int) (x y : α → Int) :
    2*total (fun i => (a+x i)*(a+y i)) rows - total (fun i => (x i+y i)^2) rows =
      2*total (fun _ => 1) rows*a^2 + 2*a*(total x rows + total y rows) -
      (total (fun i => (x i)^2) rows + total (fun i => (y i)^2) rows) := by
  induction rows with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total]
    grind

/-- Exact squared antialignment defect. The centered left and right endpoints
of a matching have mass at least -B and energy at most E apiece. -/
theorem antialignment_defect {α : Type} (rows : List α) (x y : α → Int) (a B E : Int)
    (ha : 0 ≤ a) (hx : -B ≤ total x rows) (hy : -B ≤ total y rows)
    (ex : total (fun i => (x i)^2) rows ≤ E)
    (ey : total (fun i => (y i)^2) rows ≤ E) :
    total (fun i => (x i+y i)^2) rows ≤ 2*total (fun i => (a+x i)*(a+y i)) rows +
      2*(E-total (fun _ => 1) rows*a^2)+4*a*B := by
  have hm := Int.mul_nonneg ha (show 0 ≤ total x rows+total y rows+2*B by omega)
  have h := row_identity rows a x y
  have reduce (a B E n C S X Y U V : Int)
      (h₁ : 0 ≤ a*(X+Y+2*B)) (h₂ : U+V ≤ 2*E)
      (h₃ : 2*C-S=2*n*a^2+2*a*(X+Y)-(U+V)) :
      S ≤ 2*C+2*(E-n*a^2)+4*a*B := by
    have e : 2*C+2*(E-n*a^2)+4*a*B-S =
        2*(a*(X+Y+2*B)) + (2*E-(U+V)) := by grind
    omega
  exact reduce a B E _ _ _ _ _ _ _ hm (by omega) h

end Erdos41.IntegerHistogram
#print axioms Erdos41.IntegerHistogram.antialignment_defect

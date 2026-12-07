import FormalConjectures.ErdosProblems.«661»

namespace Fleet661

theorem line_translation_norm_expansion (ux uy dx dy t : ℤ) :
    (t*ux+dx)^2+(t*uy+dy)^2 =
      (ux^2+uy^2)*t^2+2*(ux*dx+uy*dy)*t+(dx^2+dy^2) := by
  ring

theorem line_translation_elimination (a b c db dc t : ℤ) :
    4*db^2*(a*t^2+2*b*t+c) -
      (2*db*t+dc)*(2*a*db*t+4*b*db-a*dc) =
        a*dc^2-4*b*db*dc+4*c*db^2 := by
  ring

theorem line_translation_elimination_norm (ux uy dx dy db dc : ℤ) :
    (ux^2+uy^2)*dc^2-4*(ux*dx+uy*dy)*db*dc+4*(dx^2+dy^2)*db^2 =
      (2*db*dx-dc*ux)^2+(2*db*dy-dc*uy)^2 := by
  ring

theorem line_translation_gap (b B c C t : ℤ)
    (ht : 0 < t) (hgap : |c-C| < 2*t)
    (heq : 2*b*t+c = 2*B*t+C) : b = B := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : b+1 ≤ B := by omega
    have hm := mul_le_mul_of_nonneg_right hb (le_of_lt ht)
    have hc := (abs_lt.mp hgap).2
    nlinarith only [hm, hc, heq]
  · have hb : B+1 ≤ b := by omega
    have hm := mul_le_mul_of_nonneg_right hb (le_of_lt ht)
    have hc := (abs_lt.mp hgap).1
    nlinarith only [hm, hc, heq]

end Fleet661

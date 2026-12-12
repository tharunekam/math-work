import Mathlib

namespace Fleet661ReciprocalInversion

theorem shell_collision (ax ay bx by : ℤ)
    (h : (bx-ax)^2+(by-ay)^2=2*(ax^2+ay^2)) :
    (ax+bx)^2+(ay+by)^2=2*(bx^2+by^2) := by
  nlinarith

theorem completed_square (s r P x y ax ay : ℤ)
    (ha : ax^2+ay^2=P)
    (h : (s-r)*(x^2+y^2)+2*s*(ax*x+ay*y)+s*P=0) :
    ((s-r)*x+s*ax)^2+((s-r)*y+s*ay)^2=s*r*P := by
  calc
    _ = (s-r)*((s-r)*(x^2+y^2)+2*s*(ax*x+ay*y)+s*P)
          +s*r*P+s^2*(ax^2+ay^2-P) := by ring
    _ = _ := by rw [h, ha]; ring

theorem odd_pin_not_line (P t k : ℤ) (hP : P=2*k+1) :
    2*t+P≠0 := by omega

end Fleet661ReciprocalInversion

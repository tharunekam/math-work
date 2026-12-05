import FleetHelpers.FourColorScore

namespace FleetHelpers.FourColorCase0000

open FleetHelpers.FourColorScore

theorem bound : SortedBound 176 := by
  intro a b c d hab hbc hcd hd
  have eval : score 176 a b c d = 6*a*b*c + 6*a*b*d + 6*a*c*d := by
    have e0 : coefficient 176 0 = 0 := by rfl
    have e1 : coefficient 176 1 = 0 := by rfl
    have e2 : coefficient 176 2 = 0 := by rfl
    have e3 : coefficient 176 3 = 0 := by rfl
    have e4 : coefficient 176 4 = 1 := by rfl
    have e5 : coefficient 176 5 = 1 := by rfl
    have e6 : coefficient 176 6 = 0 := by rfl
    have e7 : coefficient 176 7 = 1 := by rfl
    have e8 : coefficient 176 8 = 0 := by rfl
    have e9 : coefficient 176 9 = 0 := by rfl
    have e10 : coefficient 176 10 = 0 := by rfl
    have e11 : coefficient 176 11 = 0 := by rfl
    have e12 : coefficient 176 12 = 0 := by rfl
    have e13 : coefficient 176 13 = 0 := by rfl
    have e14 : coefficient 176 14 = 0 := by rfl
    have e15 : coefficient 176 15 = 0 := by rfl
    simp only [score,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
    <;> ring
  rw [eval]
  let y0 : ℝ := (a + (-1:ℝ)*b)
  have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith
  let y1 : ℝ := (b + (-1:ℝ)*c)
  have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
  let y2 : ℝ := (c + (-1:ℝ)*d)
  have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
  let y3 : ℝ := (d)
  have hy3 : 0 ≤ y3 := by dsimp [y3]; linarith
  have positive : (0:ℝ) ≤ 5*y0^3 + 30*y0^2*y1 + 45*y0^2*y2 + 60*y0^2*y3 + 60*y0*y1^2 + 126*y0*y1*y2 + 132*y0*y1*y3 + 81*y0*y2^2 + 144*y0*y2*y3 + 78*y0*y3^2 + 40*y1^3 + 126*y1^2*y2 + 132*y1^2*y3 + 162*y1*y2^2 + 342*y1*y2*y3 + 210*y1*y3^2 + 81*y2^3 + 270*y2^2*y3 + 342*y2*y3^2 + 158*y3^3 := by positivity
  have expansion : 5*y0^3 + 30*y0^2*y1 + 45*y0^2*y2 + 60*y0^2*y3 + 60*y0*y1^2 + 126*y0*y1*y2 + 132*y0*y1*y3 + 81*y0*y2^2 + 144*y0*y2*y3 + 78*y0*y3^2 + 40*y1^3 + 126*y1^2*y2 + 132*y1^2*y3 + 162*y1*y2^2 + 342*y1*y2*y3 + 210*y1*y3^2 + 81*y2^3 + 270*y2^2*y3 + 342*y2*y3^2 + 158*y3^3 = 1*(5*(a+b+c+d)^3 - 9*(6*a*b*c + 6*a*b*d + 6*a*c*d)) := by
    dsimp [y0,y1,y2,y3]
    ring
  rw [expansion] at positive
  linarith only [positive]

end FleetHelpers.FourColorCase0000

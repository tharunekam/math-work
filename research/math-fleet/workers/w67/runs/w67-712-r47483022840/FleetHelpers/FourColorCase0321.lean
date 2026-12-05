import FleetHelpers.FourColorScore

namespace FleetHelpers.FourColorCase0321

open FleetHelpers.FourColorScore

theorem bound : SortedBound 434 := by
  intro a b c d hab hbc hcd hd
  have eval : score 434 a b c d = 3*a^2*c + 6*a*b*c + 6*a*b*d + 6*a*c*d + 3*a*d^2 := by
    have e0 : coefficient 434 0 = 0 := by rfl
    have e1 : coefficient 434 1 = 1 := by rfl
    have e2 : coefficient 434 2 = 0 := by rfl
    have e3 : coefficient 434 3 = 0 := by rfl
    have e4 : coefficient 434 4 = 1 := by rfl
    have e5 : coefficient 434 5 = 1 := by rfl
    have e6 : coefficient 434 6 = 0 := by rfl
    have e7 : coefficient 434 7 = 1 := by rfl
    have e8 : coefficient 434 8 = 1 := by rfl
    have e9 : coefficient 434 9 = 0 := by rfl
    have e10 : coefficient 434 10 = 0 := by rfl
    have e11 : coefficient 434 11 = 0 := by rfl
    have e12 : coefficient 434 12 = 0 := by rfl
    have e13 : coefficient 434 13 = 0 := by rfl
    have e14 : coefficient 434 14 = 0 := by rfl
    have e15 : coefficient 434 15 = 0 := by rfl
    simp only [score,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
    <;> ring
  rw [eval]
  by_cases h0 : 0 ≤ ((-1:ℝ)*a + b + d)
  ·
    let y0 : ℝ := (a + (-1:ℝ)*b)
    have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith
    let y1 : ℝ := (b + (-1:ℝ)*c)
    have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
    let y2 : ℝ := (c + (-1:ℝ)*d)
    have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
    let y3 : ℝ := ((-1:ℝ)*a + b + d)
    have hy3 : 0 ≤ y3 := by dsimp [y3]; linarith
    have positive : (0:ℝ) ≤ 139*y0^3 + 237*y0^2*y1 + 288*y0^2*y2 + 339*y0^2*y3 + 165*y0*y1^2 + 306*y0*y1*y2 + 336*y0*y1*y3 + 216*y0*y2^2 + 504*y0*y2*y3 + 309*y0*y3^2 + 40*y1^3 + 99*y1^2*y2 + 105*y1^2*y3 + 108*y1*y2^2 + 234*y1*y2*y3 + 129*y1*y3^2 + 54*y2^3 + 189*y2^2*y3 + 234*y2*y3^2 + 104*y3^3 := by positivity
    have expansion : 139*y0^3 + 237*y0^2*y1 + 288*y0^2*y2 + 339*y0^2*y3 + 165*y0*y1^2 + 306*y0*y1*y2 + 336*y0*y1*y3 + 216*y0*y2^2 + 504*y0*y2*y3 + 309*y0*y3^2 + 40*y1^3 + 99*y1^2*y2 + 105*y1^2*y3 + 108*y1*y2^2 + 234*y1*y2*y3 + 129*y1*y3^2 + 54*y2^3 + 189*y2^2*y3 + 234*y2*y3^2 + 104*y3^3 = 1*(5*(a+b+c+d)^3 - 9*(3*a^2*c + 6*a*b*c + 6*a*b*d + 6*a*c*d + 3*a*d^2)) := by
      dsimp [y0,y1,y2,y3]
      ring
    rw [expansion] at positive
    linarith only [positive]
  ·
    let y0 : ℝ := (a + (-1:ℝ)*b + (-1:ℝ)*d)
    have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith
    let y1 : ℝ := (b + (-1:ℝ)*c)
    have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
    let y2 : ℝ := (c + (-1:ℝ)*d)
    have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
    let y3 : ℝ := (d)
    have hy3 : 0 ≤ y3 := by dsimp [y3]; linarith
    have positive : (0:ℝ) ≤ 5*y0^3 + 30*y0^2*y1 + 18*y0^2*y2 + 48*y0^2*y3 + 60*y0*y1^2 + 72*y0*y1*y2 + 138*y0*y1*y3 + 27*y0*y2^2 + 72*y0*y2*y3 + 78*y0*y3^2 + 40*y1^3 + 99*y1^2*y2 + 165*y1^2*y3 + 108*y1*y2^2 + 306*y1*y2*y3 + 237*y1*y3^2 + 54*y2^3 + 216*y2^2*y3 + 288*y2*y3^2 + 139*y3^3 := by positivity
    have expansion : 5*y0^3 + 30*y0^2*y1 + 18*y0^2*y2 + 48*y0^2*y3 + 60*y0*y1^2 + 72*y0*y1*y2 + 138*y0*y1*y3 + 27*y0*y2^2 + 72*y0*y2*y3 + 78*y0*y3^2 + 40*y1^3 + 99*y1^2*y2 + 165*y1^2*y3 + 108*y1*y2^2 + 306*y1*y2*y3 + 237*y1*y3^2 + 54*y2^3 + 216*y2^2*y3 + 288*y2*y3^2 + 139*y3^3 = 1*(5*(a+b+c+d)^3 - 9*(3*a^2*c + 6*a*b*c + 6*a*b*d + 6*a*c*d + 3*a*d^2)) := by
      dsimp [y0,y1,y2,y3]
      ring
    rw [expansion] at positive
    linarith only [positive]

end FleetHelpers.FourColorCase0321

import FleetHelpers.FourColorScore

namespace FleetHelpers.FourColorCase1059

open FleetHelpers.FourColorScore

theorem bound : SortedBound 12350 := by
  intro a b c d hab hbc hcd hd
  have eval : score 12350 a b c d = 3*a^2*c + 3*a^2*d + 3*a*b^2 + 6*a*b*c + 6*a*b*d + 6*b*c*d + 3*b*d^2 := by
    have e0 : coefficient 12350 0 = 0 := by rfl
    have e1 : coefficient 12350 1 = 1 := by rfl
    have e2 : coefficient 12350 2 = 1 := by rfl
    have e3 : coefficient 12350 3 = 1 := by rfl
    have e4 : coefficient 12350 4 = 1 := by rfl
    have e5 : coefficient 12350 5 = 1 := by rfl
    have e6 : coefficient 12350 6 = 0 := by rfl
    have e7 : coefficient 12350 7 = 0 := by rfl
    have e8 : coefficient 12350 8 = 0 := by rfl
    have e9 : coefficient 12350 9 = 0 := by rfl
    have e10 : coefficient 12350 10 = 0 := by rfl
    have e11 : coefficient 12350 11 = 0 := by rfl
    have e12 : coefficient 12350 12 = 1 := by rfl
    have e13 : coefficient 12350 13 = 1 := by rfl
    have e14 : coefficient 12350 14 = 0 := by rfl
    have e15 : coefficient 12350 15 = 0 := by rfl
    simp only [score,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
    <;> ring
  rw [eval]
  by_cases h0 : 0 ≤ ((-1:ℝ)*a + b + (4:ℝ)*d)
  ·
    by_cases h1 : 0 ≤ ((-4:ℝ)*a + (-4:ℝ)*b + (8:ℝ)*c + (16:ℝ)*d)
    ·
      let y0 : ℝ := (a + (-1:ℝ)*b)
      have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith
      let y1 : ℝ := ((2:ℝ)*b + (-2:ℝ)*c)
      have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
      let y2 : ℝ := ((4:ℝ)*c + (-4:ℝ)*d)
      have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
      let y3 : ℝ := ((-1:ℝ)*a + (-1:ℝ)*b + (2:ℝ)*c + (4:ℝ)*d)
      have hy3 : 0 ≤ y3 := by dsimp [y3]; linarith
      have positive : (0:ℝ) ≤ 454*y0^3 + 930*y0^2*y1 + 315*y0^2*y2 + 222*y0^2*y3 + 390*y0*y1^2 + 306*y0*y1*y2 + 12*y0*y1*y3 + 81*y0*y2^2 + 126*y0*y2*y3 + 138*y0*y3^2 + 130*y1^3 + 207*y1^2*y2 + 114*y1^2*y3 + 135*y1*y2^2 + 234*y1*y2*y3 + 138*y1*y3^2 + 27*y2^3 + 81*y2^2*y3 + 99*y2*y3^2 + 50*y3^3 := by positivity
      have expansion : 454*y0^3 + 930*y0^2*y1 + 315*y0^2*y2 + 222*y0^2*y3 + 390*y0*y1^2 + 306*y0*y1*y2 + 12*y0*y1*y3 + 81*y0*y2^2 + 126*y0*y2*y3 + 138*y0*y3^2 + 130*y1^3 + 207*y1^2*y2 + 114*y1^2*y3 + 135*y1*y2^2 + 234*y1*y2*y3 + 138*y1*y3^2 + 27*y2^3 + 81*y2^2*y3 + 99*y2*y3^2 + 50*y3^3 = 64*(5*(a+b+c+d)^3 - 9*(3*a^2*c + 3*a^2*d + 3*a*b^2 + 6*a*b*c + 6*a*b*d + 6*b*c*d + 3*b*d^2)) := by
        dsimp [y0,y1,y2,y3]
        ring
      rw [expansion] at positive
      linarith only [positive]
    ·
      let y0 : ℝ := (a + (-1:ℝ)*b)
      have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith
      let y1 : ℝ := ((2:ℝ)*a + (2:ℝ)*b + (-4:ℝ)*c + (-8:ℝ)*d)
      have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
      let y2 : ℝ := ((4:ℝ)*c + (-4:ℝ)*d)
      have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
      let y3 : ℝ := ((-1:ℝ)*a + b + (4:ℝ)*d)
      have hy3 : 0 ≤ y3 := by dsimp [y3]; linarith
      have positive : (0:ℝ) ≤ 454*y0^3 + 354*y0^2*y1 + 315*y0^2*y2 + 930*y0^2*y3 + 129*y0*y1^2 + 90*y0*y1*y2 + 384*y0*y1*y3 + 81*y0*y2^2 + 306*y0*y2*y3 + 390*y0*y3^2 + 13*y1^3 + 18*y1^2*y2 + 75*y1^2*y3 + 27*y1*y2^2 + 90*y1*y2*y3 + 138*y1*y3^2 + 27*y2^3 + 135*y2^2*y3 + 207*y2*y3^2 + 130*y3^3 := by positivity
      have expansion : 454*y0^3 + 354*y0^2*y1 + 315*y0^2*y2 + 930*y0^2*y3 + 129*y0*y1^2 + 90*y0*y1*y2 + 384*y0*y1*y3 + 81*y0*y2^2 + 306*y0*y2*y3 + 390*y0*y3^2 + 13*y1^3 + 18*y1^2*y2 + 75*y1^2*y3 + 27*y1*y2^2 + 90*y1*y2*y3 + 138*y1*y3^2 + 27*y2^3 + 135*y2^2*y3 + 207*y2*y3^2 + 130*y3^3 = 64*(5*(a+b+c+d)^3 - 9*(3*a^2*c + 3*a^2*d + 3*a*b^2 + 6*a*b*c + 6*a*b*d + 6*b*c*d + 3*b*d^2)) := by
        dsimp [y0,y1,y2,y3]
        ring
      rw [expansion] at positive
      linarith only [positive]
  ·
    let y0 : ℝ := (a + (-1:ℝ)*b + (-4:ℝ)*d)
    have hy0 : 0 ≤ y0 := by dsimp [y0]; linarith
    let y1 : ℝ := (b + (-1:ℝ)*c)
    have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
    let y2 : ℝ := (c + (-1:ℝ)*d)
    have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
    let y3 : ℝ := (d)
    have hy3 : 0 ≤ y3 := by dsimp [y3]; linarith
    have positive : (0:ℝ) ≤ 5*y0^3 + 30*y0^2*y1 + 18*y0^2*y2 + 66*y0^2*y3 + 33*y0*y1^2 + 18*y0*y1*y2 + 210*y0*y1*y3 + 126*y0*y2*y3 + 285*y0*y3^2 + 13*y1^3 + 18*y1^2*y2 + 129*y1^2*y3 + 27*y1*y2^2 + 90*y1*y2*y3 + 354*y1*y3^2 + 27*y2^3 + 81*y2^2*y3 + 315*y2*y3^2 + 454*y3^3 := by positivity
    have expansion : 5*y0^3 + 30*y0^2*y1 + 18*y0^2*y2 + 66*y0^2*y3 + 33*y0*y1^2 + 18*y0*y1*y2 + 210*y0*y1*y3 + 126*y0*y2*y3 + 285*y0*y3^2 + 13*y1^3 + 18*y1^2*y2 + 129*y1^2*y3 + 27*y1*y2^2 + 90*y1*y2*y3 + 354*y1*y3^2 + 27*y2^3 + 81*y2^2*y3 + 315*y2*y3^2 + 454*y3^3 = 1*(5*(a+b+c+d)^3 - 9*(3*a^2*c + 3*a^2*d + 3*a*b^2 + 6*a*b*c + 6*a*b*d + 6*b*c*d + 3*b*d^2)) := by
      dsimp [y0,y1,y2,y3]
      ring
    rw [expansion] at positive
    linarith only [positive]

end FleetHelpers.FourColorCase1059

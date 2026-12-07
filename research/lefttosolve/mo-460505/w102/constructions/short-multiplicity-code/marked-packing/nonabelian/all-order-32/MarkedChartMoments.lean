import Init.Omega

namespace MarkedChartMoments

/-- The eleven entries count hyperplanes containing 8 through 18 positive marks.
The triple deficit is the number of projected collinear triples. -/
structure Histogram where
  x8 : Int
  x9 : Int
  x10 : Int
  x11 : Int
  x12 : Int
  x13 : Int
  x14 : Int
  x15 : Int
  x16 : Int
  x17 : Int
  x18 : Int
  ell : Int

structure Admissible (h : Histogram) : Prop where
  nonneg8 : 0 ≤ h.x8
  nonneg9 : 0 ≤ h.x9
  nonneg10 : 0 ≤ h.x10
  nonneg11 : 0 ≤ h.x11
  nonneg12 : 0 ≤ h.x12
  nonneg13 : 0 ≤ h.x13
  nonneg14 : 0 ≤ h.x14
  nonneg15 : 0 ≤ h.x15
  nonneg16 : 0 ≤ h.x16
  nonneg17 : 0 ≤ h.x17
  nonneg18 : 0 ≤ h.x18
  nonnegTriple : 0 ≤ h.ell
  m0 : 1 * h.x8 + 1 * h.x9 + 1 * h.x10 + 1 * h.x11 + 1 * h.x12 + 1 * h.x13 + 1 * h.x14 + 1 * h.x15 + 1 * h.x16 + 1 * h.x17 + 1 * h.x18 = 729
  m1 : 8 * h.x8 + 9 * h.x9 + 10 * h.x10 + 11 * h.x11 + 12 * h.x12 + 13 * h.x13 + 14 * h.x14 + 15 * h.x15 + 16 * h.x16 + 17 * h.x17 + 18 * h.x18 = 7776
  m2 : 28 * h.x8 + 36 * h.x9 + 45 * h.x10 + 55 * h.x11 + 66 * h.x12 + 78 * h.x13 + 91 * h.x14 + 105 * h.x15 + 120 * h.x16 + 136 * h.x17 + 153 * h.x18 = 40176
  m3 : 56 * h.x8 + 84 * h.x9 + 120 * h.x10 + 165 * h.x11 + 220 * h.x12 + 286 * h.x13 + 364 * h.x14 + 455 * h.x15 + 560 * h.x16 + 680 * h.x17 + 816 * h.x18 + 27 * h.ell = 133920

theorem defect (h : Histogram) (a : Admissible h) :
    20 * h.x9 + 24 * h.x10 + 18 * h.x11 + 8 * h.x12 + 14 * h.x15 + 48 * h.x16 + 108 * h.x17 + 200 * h.x18 + 162 * h.ell = 1296 := by
  calc
    _ = 6 * (56 * h.x8 + 84 * h.x9 + 120 * h.x10 + 165 * h.x11 + 220 * h.x12 + 286 * h.x13 + 364 * h.x14 + 455 * h.x15 + 560 * h.x16 + 680 * h.x17 + 816 * h.x18 + 27 * h.ell) - 64 * (28 * h.x8 + 36 * h.x9 + 45 * h.x10 + 55 * h.x11 + 66 * h.x12 + 78 * h.x13 + 91 * h.x14 + 105 * h.x15 + 120 * h.x16 + 136 * h.x17 + 153 * h.x18) + 364 * (8 * h.x8 + 9 * h.x9 + 10 * h.x10 + 11 * h.x11 + 12 * h.x12 + 13 * h.x13 + 14 * h.x14 + 15 * h.x15 + 16 * h.x16 + 17 * h.x17 + 18 * h.x18) - 1456 * (1 * h.x8 + 1 * h.x9 + 1 * h.x10 + 1 * h.x11 + 1 * h.x12 + 1 * h.x13 + 1 * h.x14 + 1 * h.x15 + 1 * h.x16 + 1 * h.x17 + 1 * h.x18) := by omega
    _ = 1296 := by rw [a.m3, a.m2, a.m1, a.m0]; decide

set_option maxHeartbeats 2000000 in
theorem at_most_seven (h : Histogram) (a : Admissible h) : h.ell ≤ 7 := by
  have D := defect h a
  have p9 := a.nonneg9
  have p10 := a.nonneg10
  have p11 := a.nonneg11
  have p12 := a.nonneg12
  have p15 := a.nonneg15
  have p16 := a.nonneg16
  have p17 := a.nonneg17
  have p18 := a.nonneg18
  have upper : h.ell ≤ 8 := by omega
  by_cases small : h.ell ≤ 7
  · exact small
  · have endpoint : h.ell = 8 := by omega
    have z9 : h.x9 = 0 := by omega
    have z10 : h.x10 = 0 := by omega
    have z11 : h.x11 = 0 := by omega
    have z12 : h.x12 = 0 := by omega
    have z15 : h.x15 = 0 := by omega
    have z16 : h.x16 = 0 := by omega
    have z17 : h.x17 = 0 := by omega
    have z18 : h.x18 = 0 := by omega
    have m0 := a.m0
    have m1 := a.m1
    have m2 := a.m2
    simp [z9, z10, z11, z12, z15, z16, z17, z18] at m0 m1 m2
    clear D p9 p10 p11 p12 p15 p16 p17 p18 z9 z10 z11 z12 z15 z16 z17 z18
    have first : 5 * h.x13 + 6 * h.x14 = 1944 := by omega
    have second : 50 * h.x13 + 63 * h.x14 = 19764 := by omega
    have fourteen : h.x14 = 108 := by omega
    have impossible : 5 * h.x13 = 1296 := by omega
    omega

theorem cubic_total_lower (h : Histogram) (a : Admissible h) :
    1539 ≤ 1728 - 27 * h.ell := by
  have bound := at_most_seven h a
  omega

theorem many_high_charts (h : Histogram) (a : Admissible h) :
    3780 + 675 * h.ell ≤ 140 * (h.x14 + h.x15 + h.x16 + h.x17 + h.x18) := by
  have exact_sum : (-140 : Int) * h.x9 + (-185 : Int) * h.x10 + (-160 : Int) * h.x11 + (-90 : Int) * h.x12 + (85 : Int) * h.x14 + (140 : Int) * h.x15 + (140 : Int) * h.x16 + (60 : Int) * h.x17 + (-125 : Int) * h.x18 = 3780 + 675 * h.ell := by
    calc
      _ = 7540 * (1 * h.x8 + 1 * h.x9 + 1 * h.x10 + 1 * h.x11 + 1 * h.x12 + 1 * h.x13 + 1 * h.x14 + 1 * h.x15 + 1 * h.x16 + 1 * h.x17 + 1 * h.x18) - 1800 * (8 * h.x8 + 9 * h.x9 + 10 * h.x10 + 11 * h.x11 + 12 * h.x12 + 13 * h.x13 + 14 * h.x14 + 15 * h.x15 + 16 * h.x16 + 17 * h.x17 + 18 * h.x18) + 295 * (28 * h.x8 + 36 * h.x9 + 45 * h.x10 + 55 * h.x11 + 66 * h.x12 + 78 * h.x13 + 91 * h.x14 + 105 * h.x15 + 120 * h.x16 + 136 * h.x17 + 153 * h.x18) - 25 * (56 * h.x8 + 84 * h.x9 + 120 * h.x10 + 165 * h.x11 + 220 * h.x12 + 286 * h.x13 + 364 * h.x14 + 455 * h.x15 + 560 * h.x16 + 680 * h.x17 + 816 * h.x18 + 27 * h.ell) + 675 * h.ell := by omega
      _ = _ := by rw [a.m0, a.m1, a.m2, a.m3]; omega
  have p9 := a.nonneg9
  have p10 := a.nonneg10
  have p11 := a.nonneg11
  have p12 := a.nonneg12
  have p14 := a.nonneg14
  have p17 := a.nonneg17
  have p18 := a.nonneg18
  omega

end MarkedChartMoments

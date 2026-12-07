import Mathlib

namespace FleetHelpers.CentreProjectionCaps

theorem bound6_3 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x2 + 2 * x3 ≤ 6)
    (h1 : x1 + x2 + x3 ≤ 7)
    (h2 : x5 ≤ 6)
    (h3 : 2 * x1 + x2 + 3 * x4 + 2 * x5 ≤ 21)
    (h4 : x0 ≤ 0) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 13 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 333333335 h0) (Nat.mul_le_mul_left 333333335 h1)) (Nat.mul_le_mul_left 333333335 h2)) (Nat.mul_le_mul_left 333333335 h3)) (Nat.mul_le_mul_left 1000000001 h4))
  omega

theorem bound7_4 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x2 + 2 * x3 ≤ 14)
    (h1 : 3 * x1 + 2 * x2 + x3 + 4 * x4 + 3 * x5 ≤ 52)
    (h2 : x0 ≤ 0) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 22 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 333333335 h0) (Nat.mul_le_mul_left 333333335 h1)) (Nat.mul_le_mul_left 1000000001 h2))
  omega

theorem bound8_5 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 3 * x2 + 4 * x3 ≤ 70)
    (h1 : x1 + x2 + x3 ≤ 23)
    (h2 : x5 ≤ 10)
    (h3 : x1 + 5 * x4 + x5 ≤ 15)
    (h4 : 6 * x1 + 3 * x2 + x3 + 10 * x4 + 6 * x5 ≤ 130)
    (h5 : x0 ≤ 0) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 33 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80000001 h0) (Nat.mul_le_mul_left 640000002 h1)) (Nat.mul_le_mul_left 640000002 h2)) (Nat.mul_le_mul_left 120000002 h3)) (Nat.mul_le_mul_left 40000001 h4)) (Nat.mul_le_mul_left 1000000001 h5))
  omega

theorem bound9_5 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 ≤ 1)
    (h1 : x0 + x1 + x2 + x3 ≤ 36)
    (h2 : x5 ≤ 15)
    (h3 : 6 * x1 + 6 * x2 + 3 * x3 + 10 * x4 + 12 * x5 ≤ 390)
    (h4 : 10 * x0 + 6 * x1 + 3 * x2 + x3 + 10 * x4 + 6 * x5 ≤ 230)
    (h5 : x1 + 2 * x2 + 3 * x3 + x4 + 2 * x5 ≤ 99) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 52 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 61224491 h0) (Nat.mul_le_mul_left 326530614 h1)) (Nat.mul_le_mul_left 20408165 h2)) (Nat.mul_le_mul_left 20408165 h3)) (Nat.mul_le_mul_left 61224491 h4)) (Nat.mul_le_mul_left 183673471 h5))
  omega

theorem bound9_6 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x2 + 2 * x3 ≤ 46)
    (h1 : x1 + x2 + x3 ≤ 36)
    (h2 : x5 ≤ 12)
    (h3 : 5 * x1 + 4 * x2 + 3 * x3 + 6 * x4 + 5 * x5 ≤ 198)
    (h4 : x0 ≤ 0) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 48 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 166666668 h0) (Nat.mul_le_mul_left 166666668 h1)) (Nat.mul_le_mul_left 166666668 h2)) (Nat.mul_le_mul_left 166666668 h3)) (Nat.mul_le_mul_left 1000000001 h4))
  omega

theorem bound10_6 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 6 * x0 + 5 * x1 + 4 * x2 + 3 * x3 ≤ 216)
    (h1 : x1 + 2 * x2 + 3 * x3 ≤ 108)
    (h2 : 6 * x0 + 5 * x1 + 4 * x2 + 3 * x3 + 6 * x4 + 5 * x5 ≤ 312)
    (h3 : x1 + 2 * x2 + 3 * x3 + x4 + 2 * x5 ≤ 144) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 72 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23809525 h0) (Nat.mul_le_mul_left 23809525 h1)) (Nat.mul_le_mul_left 142857144 h2)) (Nat.mul_le_mul_left 142857144 h3))
  omega

theorem bound10_7 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x2 + 2 * x3 ≤ 72)
    (h1 : 6 * x1 + 5 * x2 + 4 * x3 + 7 * x4 + 6 * x5 ≤ 336)
    (h2 : x0 ≤ 0) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 68 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 166666668 h0) (Nat.mul_le_mul_left 166666668 h1)) (Nat.mul_le_mul_left 1000000001 h2))
  omega

theorem bound12_5 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 102)
    (h1 : 5 * x0 + 4 * x1 + 3 * x2 + 2 * x3 + 5 * x4 + 4 * x5 ≤ 510)
    (h2 : 3 * x0 + 4 * x1 + 5 * x2 + 6 * x3 + 4 * x4 + 5 * x5 ≤ 606) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 135 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111111113 h0) (Nat.mul_le_mul_left 111111113 h1)) (Nat.mul_le_mul_left 111111113 h2))
  omega

theorem bound12_8 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 102)
    (h1 : x0 + x4 ≤ 3)
    (h2 : x5 ≤ 24)
    (h3 : x1 + 8 * x4 + 2 * x5 ≤ 72)
    (h4 : 21 * x1 + 30 * x2 + 30 * x3 + 28 * x4 + 42 * x5 ≤ 4032) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 128 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 769230771 h0) (Nat.mul_le_mul_left 230769232 h1)) (Nat.mul_le_mul_left 538461540 h2)) (Nat.mul_le_mul_left 69230771 h3)) (Nat.mul_le_mul_left 7692309 h4))
  omega

theorem bound13_9 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x1 + 2 * x2 + 3 * x3 ≤ 306)
    (h1 : x5 ≤ 27)
    (h2 : 9 * x0 + 8 * x1 + 7 * x2 + 6 * x3 + 9 * x4 + 8 * x5 ≤ 1152) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 165 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111111113 h0) (Nat.mul_le_mul_left 111111113 h1)) (Nat.mul_le_mul_left 111111113 h2))
  omega

theorem bound14_9 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 9 * x0 + 16 * x1 + 21 * x2 + 24 * x3 ≤ 3672)
    (h1 : x1 + 3 * x2 + 6 * x3 ≤ 612)
    (h2 : x5 ≤ 36)
    (h3 : 56 * x1 + 105 * x2 + 120 * x3 + 84 * x4 + 168 * x5 ≤ 24192)
    (h4 : 9 * x0 + 8 * x1 + 7 * x2 + 6 * x3 + 9 * x4 + 8 * x5 ≤ 1512) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 213 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5774034 h0) (Nat.mul_le_mul_left 27465669 h1)) (Nat.mul_le_mul_left 67415732 h2)) (Nat.mul_le_mul_left 468166 h3)) (Nat.mul_le_mul_left 106741575 h4))
  omega

theorem bound14_10 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 9 * x1 + 16 * x2 + 21 * x3 ≤ 3060)
    (h1 : x0 + x1 + x2 + x3 ≤ 174)
    (h2 : x0 + x4 ≤ 3)
    (h3 : x5 ≤ 30)
    (h4 : x1 + 10 * x4 + 2 * x5 ≤ 90)
    (h5 : 126 * x1 + 140 * x2 + 105 * x3 + 210 * x4 + 252 * x5 ≤ 30240) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 206 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6410258 h0) (Nat.mul_le_mul_left 769230771 h1)) (Nat.mul_le_mul_left 230769232 h2)) (Nat.mul_le_mul_left 653846155 h3)) (Nat.mul_le_mul_left 57692309 h4)) (Nat.mul_le_mul_left 915752 h5))
  omega

theorem bound15_9 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 2 * x0 + 3 * x1 + 4 * x2 + 5 * x3 ≤ 870)
    (h1 : x5 ≤ 45)
    (h2 : 9 * x0 + 8 * x1 + 7 * x2 + 6 * x3 + 9 * x4 + 8 * x5 ≤ 1926)
    (h3 : 2 * x0 + 3 * x1 + 4 * x2 + 5 * x3 + 3 * x4 + 4 * x5 ≤ 1065) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 267 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30303032 h0) (Nat.mul_le_mul_left 30303032 h1)) (Nat.mul_le_mul_left 90909092 h2)) (Nat.mul_le_mul_left 60606062 h3))
  omega

theorem bound15_10 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 220)
    (h1 : x5 ≤ 40)
    (h2 : x1 + 10 * x4 + 3 * x5 ≤ 180)
    (h3 : 126 * x1 + 210 * x2 + 210 * x3 + 210 * x4 + 378 * x5 ≤ 60480)
    (h4 : 45 * x0 + 36 * x1 + 28 * x2 + 21 * x3 + 45 * x4 + 36 * x5 ≤ 7560)
    (h5 : x0 + 2 * x1 + 3 * x2 + 4 * x3 + 2 * x4 + 3 * x5 ≤ 824) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 264 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 187500001 h0) (Nat.mul_le_mul_left 15625001 h1)) (Nat.mul_le_mul_left 3125001 h2)) (Nat.mul_le_mul_left 223216 h3)) (Nat.mul_le_mul_left 15625002 h4)) (Nat.mul_le_mul_left 109375002 h5))
  omega

theorem bound15_11 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x1 + 2 * x2 + 3 * x3 ≤ 522)
    (h1 : x0 + x1 + x2 + x3 ≤ 220)
    (h2 : x0 + x4 ≤ 3)
    (h3 : x5 ≤ 33)
    (h4 : x1 + 11 * x4 + 2 * x5 ≤ 99)
    (h5 : 252 * x1 + 252 * x2 + 168 * x3 + 462 * x4 + 504 * x5 ≤ 66528) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 255 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46511629 h0) (Nat.mul_le_mul_left 767441862 h1)) (Nat.mul_le_mul_left 232558141 h2)) (Nat.mul_le_mul_left 627906978 h3)) (Nat.mul_le_mul_left 46511629 h4)) (Nat.mul_le_mul_left 553711 h5))
  omega

theorem bound16_8 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 8 * x0 + 7 * x1 + 6 * x2 + 5 * x3 ≤ 1760)
    (h1 : 4 * x0 + 5 * x1 + 6 * x2 + 7 * x3 ≤ 1540)
    (h2 : 8 * x0 + 7 * x1 + 6 * x2 + 5 * x3 + 8 * x4 + 7 * x5 ≤ 2176)
    (h3 : 4 * x0 + 5 * x1 + 6 * x2 + 7 * x3 + 5 * x4 + 6 * x5 ≤ 1883) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 333 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6410258 h0) (Nat.mul_le_mul_left 6410258 h1)) (Nat.mul_le_mul_left 76923078 h2)) (Nat.mul_le_mul_left 76923078 h3))
  omega

theorem bound16_9 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 3 * x0 ≤ 42)
    (h1 : x1 + 5 * x2 + 15 * x3 ≤ 1530)
    (h2 : 3 * x0 + 4 * x1 + 5 * x2 + 6 * x3 ≤ 1320)
    (h3 : x5 ≤ 54)
    (h4 : 27 * x0 + 32 * x1 + 35 * x2 + 36 * x3 + 36 * x4 + 40 * x5 ≤ 11556)
    (h5 : 9 * x0 + 8 * x1 + 7 * x2 + 6 * x3 + 9 * x4 + 8 * x5 ≤ 2421) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 330 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3367005 h0) (Nat.mul_le_mul_left 3367005 h1)) (Nat.mul_le_mul_left 26936028 h2)) (Nat.mul_le_mul_left 30303032 h3)) (Nat.mul_le_mul_left 10101012 h4)) (Nat.mul_le_mul_left 70707072 h5))
  omega

theorem bound16_10 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 ≤ 7)
    (h1 : 2 * x0 + 3 * x1 + 4 * x2 + 5 * x3 ≤ 1100)
    (h2 : x5 ≤ 50)
    (h3 : 240 * x0 + 252 * x1 + 224 * x2 + 175 * x3 + 360 * x4 + 336 * x5 ≤ 78000)
    (h4 : 45 * x0 + 36 * x1 + 28 * x2 + 21 * x3 + 45 * x4 + 36 * x5 ≤ 9630)
    (h5 : 2 * x0 + 3 * x1 + 4 * x2 + 5 * x3 + 3 * x4 + 4 * x5 ≤ 1320) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 327 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11904763 h0) (Nat.mul_le_mul_left 62030077 h1)) (Nat.mul_le_mul_left 72681706 h2)) (Nat.mul_le_mul_left 626568 h3)) (Nat.mul_le_mul_left 13157896 h4)) (Nat.mul_le_mul_left 60776944 h5))
  omega

theorem bound16_11 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 11 * x0 + 10 * x1 + 9 * x2 + 8 * x3 ≤ 2420)
    (h1 : x0 + 2 * x1 + 3 * x2 + 4 * x3 ≤ 880)
    (h2 : 11 * x0 + 10 * x1 + 9 * x2 + 8 * x3 + 11 * x4 + 10 * x5 ≤ 2904)
    (h3 : x0 + 2 * x1 + 3 * x2 + 4 * x3 + 2 * x4 + 3 * x5 ≤ 1020) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 323 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6410258 h0) (Nat.mul_le_mul_left 6410258 h1)) (Nat.mul_le_mul_left 76923078 h2)) (Nat.mul_le_mul_left 76923078 h3))
  omega

theorem bound16_12 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x1 + 2 * x2 + 3 * x3 ≤ 660)
    (h1 : x5 ≤ 36)
    (h2 : 12 * x0 + 11 * x1 + 10 * x2 + 9 * x3 + 12 * x4 + 11 * x5 ≤ 3060) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 313 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 83333335 h0) (Nat.mul_le_mul_left 83333335 h1)) (Nat.mul_le_mul_left 83333335 h2))
  omega

theorem bound17_9 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 ≤ 23)
    (h1 : x1 + 6 * x2 + 21 * x3 ≤ 2142)
    (h2 : x0 + x1 + x2 + x3 ≤ 335)
    (h3 : 36 * x0 + 40 * x1 + 42 * x2 + 42 * x3 + 45 * x4 + 48 * x5 ≤ 16947)
    (h4 : 9 * x0 + 8 * x1 + 7 * x2 + 6 * x3 + 9 * x4 + 8 * x5 ≤ 2997) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 402 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16666668 h0) (Nat.mul_le_mul_left 2777779 h1)) (Nat.mul_le_mul_left 108333335 h2)) (Nat.mul_le_mul_left 13888890 h3)) (Nat.mul_le_mul_left 41666668 h4))
  omega

theorem bound17_10 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 3 * x0 ≤ 42)
    (h1 : 3 * x0 + 6 * x1 + 10 * x2 + 15 * x3 ≤ 3300)
    (h2 : x0 + x1 + x2 + x3 ≤ 335)
    (h3 : x5 ≤ 60)
    (h4 : 135 * x0 + 144 * x1 + 140 * x2 + 126 * x3 + 180 * x4 + 180 * x5 ≤ 57780)
    (h5 : 10 * x0 + 9 * x1 + 8 * x2 + 7 * x3 + 10 * x4 + 9 * x5 ≤ 3300) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 399 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1851853 h0) (Nat.mul_le_mul_left 18518520 h1)) (Nat.mul_le_mul_left 22222224 h2)) (Nat.mul_le_mul_left 66666668 h3)) (Nat.mul_le_mul_left 1851853 h4)) (Nat.mul_le_mul_left 66666668 h5))
  omega

theorem bound17_11 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 22 * x0 + 30 * x1 + 36 * x2 + 40 * x3 ≤ 12100)
    (h1 : x0 + 3 * x1 + 6 * x2 + 10 * x3 ≤ 2200)
    (h2 : x5 ≤ 55)
    (h3 : 22 * x0 + 30 * x1 + 36 * x2 + 40 * x3 + 33 * x4 + 40 * x5 ≤ 14520)
    (h4 : 11 * x0 + 10 * x1 + 9 * x2 + 8 * x3 + 11 * x4 + 10 * x5 ≤ 3597) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 396 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1748253 h0) (Nat.mul_le_mul_left 12820514 h1)) (Nat.mul_le_mul_left 44289046 h2)) (Nat.mul_le_mul_left 4662006 h3)) (Nat.mul_le_mul_left 76923078 h4))
  omega

theorem bound17_12 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 335)
    (h1 : x0 + 2 * x4 ≤ 12)
    (h2 : x5 ≤ 48)
    (h3 : x1 + 12 * x4 + 3 * x5 ≤ 216)
    (h4 : 462 * x1 + 630 * x2 + 504 * x3 + 924 * x4 + 1386 * x5 ≤ 266112)
    (h5 : 12 * x0 + 22 * x1 + 30 * x2 + 36 * x3 + 24 * x4 + 33 * x5 ≤ 12240) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 388 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 831460676 h0) (Nat.mul_le_mul_left 134831462 h1)) (Nat.mul_le_mul_left 587078653 h2)) (Nat.mul_le_mul_left 44943822 h3)) (Nat.mul_le_mul_left 133763 h4)) (Nat.mul_le_mul_left 2808990 h5))
  omega

theorem bound18_7 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 405)
    (h1 : 7 * x0 + 6 * x1 + 5 * x2 + 4 * x3 + 7 * x4 + 6 * x5 ≤ 2835)
    (h2 : 7 * x0 + 8 * x1 + 9 * x2 + 10 * x3 + 8 * x4 + 9 * x5 ≤ 4040) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 485 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66666668 h0) (Nat.mul_le_mul_left 66666668 h1)) (Nat.mul_le_mul_left 66666668 h2))
  omega

theorem bound18_8 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 405)
    (h1 : 8 * x0 + 7 * x1 + 6 * x2 + 5 * x3 + 8 * x4 + 7 * x5 ≤ 3232)
    (h2 : 6 * x0 + 7 * x1 + 8 * x2 + 9 * x3 + 7 * x4 + 8 * x5 ≤ 3636) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 484 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66666668 h0) (Nat.mul_le_mul_left 66666668 h1)) (Nat.mul_le_mul_left 66666668 h2))
  omega

theorem bound18_9 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 405)
    (h1 : 9 * x0 + 8 * x1 + 7 * x2 + 6 * x3 + 9 * x4 + 8 * x5 ≤ 3636)
    (h2 : 5 * x0 + 6 * x1 + 7 * x2 + 8 * x3 + 6 * x4 + 7 * x5 ≤ 3216) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 483 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66666668 h0) (Nat.mul_le_mul_left 66666668 h1)) (Nat.mul_le_mul_left 66666668 h2))
  omega

theorem bound18_10 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 405)
    (h1 : 10 * x0 + 9 * x1 + 8 * x2 + 7 * x3 + 10 * x4 + 9 * x5 ≤ 4020)
    (h2 : 4 * x0 + 5 * x1 + 6 * x2 + 7 * x3 + 5 * x4 + 6 * x5 ≤ 2793) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 481 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66666668 h0) (Nat.mul_le_mul_left 66666668 h1)) (Nat.mul_le_mul_left 66666668 h2))
  omega

theorem bound18_11 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 3 * x0 ≤ 42)
    (h1 : x0 + 4 * x1 + 10 * x2 + 20 * x3 ≤ 4400)
    (h2 : 3 * x0 + 4 * x1 + 5 * x2 + 6 * x3 ≤ 2010)
    (h3 : x5 ≤ 66)
    (h4 : 495 * x0 + 480 * x1 + 420 * x2 + 336 * x3 + 660 * x4 + 600 * x5 ≤ 211860)
    (h5 : 11 * x0 + 10 * x1 + 9 * x2 + 8 * x3 + 11 * x4 + 10 * x5 ≤ 4389) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 477 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10227274 h0) (Nat.mul_le_mul_left 6818183 h1)) (Nat.mul_le_mul_left 50000002 h2)) (Nat.mul_le_mul_left 90909092 h3)) (Nat.mul_le_mul_left 1136365 h4)) (Nat.mul_le_mul_left 22727274 h5))
  omega

theorem bound18_12 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : 2 * x0 + 3 * x1 + 4 * x2 + 5 * x3 ≤ 1675)
    (h1 : x0 + x1 + x2 + x3 ≤ 405)
    (h2 : 2 * x0 + 3 * x4 ≤ 35)
    (h3 : x5 ≤ 60)
    (h4 : 1584 * x0 + 1386 * x1 + 1008 * x2 + 630 * x3 + 2376 * x4 + 1848 * x5 ≤ 514800) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 472 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 142857144 h0) (Nat.mul_le_mul_left 47619049 h1)) (Nat.mul_le_mul_left 34013607 h2)) (Nat.mul_le_mul_left 301587303 h3)) (Nat.mul_le_mul_left 377930 h4))
  omega

theorem bound18_13 (x0 x1 x2 x3 x4 x5 : ℕ)
    (h0 : x0 + x1 + x2 + x3 ≤ 405)
    (h1 : x0 + 2 * x4 ≤ 12)
    (h2 : x5 ≤ 52)
    (h3 : x1 + 13 * x4 + 3 * x5 ≤ 234)
    (h4 : 792 * x1 + 990 * x2 + 720 * x3 + 1716 * x4 + 2376 * x5 ≤ 494208)
    (h5 : 78 * x0 + 132 * x1 + 165 * x2 + 180 * x3 + 156 * x4 + 198 * x5 ≤ 79560) :
    x0 + x1 + x2 + x3 + x4 + x5 ≤ 462 := by
  have weighted := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 801324505 h0) (Nat.mul_le_mul_left 128236004 h1)) (Nat.mul_le_mul_left 582781458 h2)) (Nat.mul_le_mul_left 39735101 h3)) (Nat.mul_le_mul_left 50172 h4)) (Nat.mul_le_mul_left 903072 h5))
  omega

end FleetHelpers.CentreProjectionCaps

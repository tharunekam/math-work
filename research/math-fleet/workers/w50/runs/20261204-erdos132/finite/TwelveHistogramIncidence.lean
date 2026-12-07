import Init.Omega

/- These necessary integer incidence equations follow by counting a hue in
all eleven vertex rows. A row of six equal lengths selects a circle through
six sites. There can be at most three such centers, by two-circle overlap. -/
namespace Erdos132.TwelveHistogramIncidence

set_option maxHeartbeats 0
set_option maxRecDepth 32768

/-- H = [3, 13, 13, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile00 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20 + x21 + x22 + x23 = 11)
    (d0 : 0 = 6)
    (d1 : x6 + x7 + x8 + x9 + x10 + x11 + 4*x12 + 4*x13 + 4*x14 + 4*x15 + 4*x16 + 4*x17 + 5*x18 + 5*x19 + 5*x20 + 5*x21 + 5*x22 + 5*x23 = 26)
    (d2 : x0 + x1 + 4*x2 + 4*x3 + 5*x4 + 5*x5 + 4*x8 + 4*x9 + 5*x10 + 5*x11 + x14 + x15 + 5*x16 + 5*x17 + x20 + x21 + 4*x22 + 4*x23 = 26)
    (d3 : 4*x0 + 5*x1 + x2 + 5*x3 + x4 + 4*x5 + 4*x6 + 5*x7 + 5*x9 + 4*x11 + x12 + 5*x13 + 5*x15 + x17 + x18 + 4*x19 + 4*x21 + x23 = 26)
    (d4 : 5*x0 + 4*x1 + 5*x2 + x3 + 4*x4 + x5 + 5*x6 + 4*x7 + 5*x8 + 4*x10 + 5*x12 + x13 + 5*x14 + x16 + 4*x18 + x19 + 4*x20 + x22 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [4, 12, 13, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile01 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 = 11)
    (d0 : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 = 8)
    (d1 : 3*x6 + 3*x7 + 3*x8 + 3*x9 + 3*x10 + 3*x11 + 4*x12 + 4*x13 + 4*x14 + 4*x15 + 4*x16 + 4*x17 = 24)
    (d2 : 4*x2 + 4*x3 + 5*x4 + 5*x5 + x8 + x9 + 5*x10 + 5*x11 + x14 + x15 + 4*x16 + 4*x17 = 26)
    (d3 : 4*x0 + 5*x1 + 5*x3 + 4*x5 + x6 + 5*x7 + 5*x9 + x11 + x12 + 4*x13 + 4*x15 + x17 = 26)
    (d4 : 5*x0 + 4*x1 + 5*x2 + 4*x4 + 5*x6 + x7 + 5*x8 + x10 + 4*x12 + x13 + 4*x14 + x16 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [5, 11, 13, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile02 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 11)
    (d0 : 2*x1 + 2*x2 + 2*x3 + 2*x4 + 2*x5 + 2*x6 + 2*x7 + 2*x8 + 2*x9 + 2*x10 + 2*x11 + 2*x12 = 10)
    (d1 : x0 + 2*x1 + 2*x2 + 2*x3 + 2*x4 + 2*x5 + 2*x6 + 3*x7 + 3*x8 + 3*x9 + 3*x10 + 3*x11 + 3*x12 = 22)
    (d2 : 3*x0 + x3 + x4 + 5*x5 + 5*x6 + x9 + x10 + 4*x11 + 4*x12 = 26)
    (d3 : 3*x0 + x1 + 5*x2 + 5*x4 + x6 + x7 + 4*x8 + 4*x10 + x12 = 26)
    (d4 : 3*x0 + 5*x1 + x2 + 5*x3 + x5 + 4*x7 + x8 + 4*x9 + x11 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [5, 12, 12, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile03 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 11)
    (d0 : 2*x1 + 2*x2 + 2*x3 + 2*x4 + 2*x5 + 2*x6 + 2*x7 + 2*x8 + 2*x9 + 2*x10 + 2*x11 + 2*x12 = 10)
    (d1 : 2*x0 + 3*x5 + 3*x6 + 3*x7 + 3*x8 + 4*x9 + 4*x10 + 4*x11 + 4*x12 = 24)
    (d2 : 2*x0 + 3*x1 + 3*x2 + 4*x3 + 4*x4 + 4*x7 + 4*x8 + 3*x11 + 3*x12 = 24)
    (d3 : 3*x0 + 5*x2 + 4*x4 + 5*x6 + x8 + 4*x10 + x12 = 26)
    (d4 : 3*x0 + 5*x1 + 4*x3 + 5*x5 + x7 + 4*x9 + x11 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [6, 10, 13, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile04 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 11)
    (d0 : x0 + 3*x1 + 3*x2 + 3*x3 + 3*x4 + 3*x5 + 3*x6 + 3*x7 + 3*x8 + 3*x9 + 3*x10 + 3*x11 + 3*x12 = 12)
    (d1 : x1 + x2 + x3 + x4 + x5 + x6 + 2*x7 + 2*x8 + 2*x9 + 2*x10 + 2*x11 + 2*x12 = 20)
    (d2 : 3*x0 + x3 + x4 + 5*x5 + 5*x6 + x9 + x10 + 4*x11 + 4*x12 = 26)
    (d3 : 3*x0 + x1 + 5*x2 + 5*x4 + x6 + x7 + 4*x8 + 4*x10 + x12 = 26)
    (d4 : 3*x0 + 5*x1 + x2 + 5*x3 + x5 + 4*x7 + x8 + 4*x9 + x11 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [6, 11, 12, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile05 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 = 11)
    (d0 : x0 + 3*x1 + 3*x2 + 3*x3 + 3*x4 + 3*x5 + 3*x6 + 3*x7 + 3*x8 = 12)
    (d1 : x0 + 2*x1 + 2*x2 + 2*x3 + 2*x4 + 3*x5 + 3*x6 + 3*x7 + 3*x8 = 22)
    (d2 : 2*x0 + 4*x3 + 4*x4 + 3*x7 + 3*x8 = 24)
    (d3 : 3*x0 + 5*x2 + x4 + 4*x6 + x8 = 26)
    (d4 : 3*x0 + 5*x1 + x3 + 4*x5 + x7 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [6, 12, 12, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile06 (x0 x1 x2 x3 x4 x5 x6 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 = 11)
    (d0 : x0 + 3*x1 + 3*x2 + 3*x3 + 3*x4 + 3*x5 + 3*x6 = 12)
    (d1 : 2*x0 + 3*x3 + 3*x4 + 4*x5 + 4*x6 = 24)
    (d2 : 2*x0 + 3*x1 + 4*x2 + 4*x4 + 3*x6 = 24)
    (d3 : 2*x0 + 4*x1 + 3*x2 + 4*x3 + 3*x5 = 24)
    (d4 : 3*x0 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [7, 9, 13, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile07 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 = 11)
    (d0 : 4*x0 + 4*x1 + 4*x2 + 4*x3 + 4*x4 + 4*x5 + 4*x6 + 4*x7 + 4*x8 + 4*x9 + 4*x10 + 4*x11 = 14)
    (d1 : x6 + x7 + x8 + x9 + x10 + x11 = 18)
    (d2 : x2 + x3 + 5*x4 + 5*x5 + x8 + x9 + 4*x10 + 4*x11 = 26)
    (d3 : x0 + 5*x1 + 5*x3 + x5 + x6 + 4*x7 + 4*x9 + x11 = 26)
    (d4 : 5*x0 + x1 + 5*x2 + x4 + 4*x6 + x7 + 4*x8 + x10 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [7, 10, 12, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile08 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 = 11)
    (d0 : 2*x0 + 4*x1 + 4*x2 + 4*x3 + 4*x4 + 4*x5 + 4*x6 + 4*x7 + 4*x8 = 14)
    (d1 : x1 + x2 + x3 + x4 + 2*x5 + 2*x6 + 2*x7 + 2*x8 = 20)
    (d2 : 2*x0 + 4*x3 + 4*x4 + 3*x7 + 3*x8 = 24)
    (d3 : 3*x0 + 5*x2 + x4 + 4*x6 + x8 = 26)
    (d4 : 3*x0 + 5*x1 + x3 + 4*x5 + x7 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [7, 11, 11, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile09 (x0 x1 x2 x3 x4 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 = 11)
    (d0 : 2*x0 + 4*x1 + 4*x2 + 4*x3 + 4*x4 = 14)
    (d1 : x0 + 2*x1 + 2*x2 + 3*x3 + 3*x4 = 22)
    (d2 : x0 + 3*x1 + 3*x2 + 2*x3 + 2*x4 = 22)
    (d3 : 3*x0 + x2 + x4 = 26)
    (d4 : 3*x0 + x1 + x3 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [7, 11, 12, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile10 (x0 x1 x2 x3 x4 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 = 11)
    (d0 : 2*x0 + 4*x1 + 4*x2 + 4*x3 + 4*x4 = 14)
    (d1 : x0 + 2*x1 + 2*x2 + 3*x3 + 3*x4 = 22)
    (d2 : 2*x0 + 4*x2 + 3*x4 = 24)
    (d3 : 2*x0 + 4*x1 + 3*x3 = 24)
    (d4 : 3*x0 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [7, 12, 12, 12, 12]. Variables index legal vertex rows in lexicographic order. -/
theorem profile11 (x0 : Nat)
    (card : x0 = 11)
    (d0 : 2*x0 = 14)
    (d1 : 2*x0 = 24)
    (d2 : 2*x0 = 24)
    (d3 : 2*x0 = 24)
    (d4 : 2*x0 = 24)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [8, 8, 13, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 = 11)
    (d0 : 5*x6 + 5*x7 + 5*x8 + 5*x9 + 5*x10 + 5*x11 = 16)
    (d1 : 5*x0 + 5*x1 + 5*x2 + 5*x3 + 5*x4 + 5*x5 = 16)
    (d2 : x2 + x3 + 4*x4 + 4*x5 + x8 + x9 + 4*x10 + 4*x11 = 26)
    (d3 : x0 + 4*x1 + 4*x3 + x5 + x6 + 4*x7 + 4*x9 + x11 = 26)
    (d4 : 4*x0 + x1 + 4*x2 + x4 + 4*x6 + x7 + 4*x8 + x10 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [8, 9, 12, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 = 11)
    (d0 : 5*x8 + 5*x9 + 5*x10 + 5*x11 + 5*x12 + 5*x13 + 5*x14 + 5*x15 = 16)
    (d1 : 6*x4 + 6*x5 + 6*x6 + 6*x7 + x12 + x13 + x14 + x15 = 18)
    (d2 : 9*x2 + 9*x3 + 3*x6 + 3*x7 + 4*x10 + 4*x11 + 3*x14 + 3*x15 = 24)
    (d3 : 10*x1 + x3 + 4*x5 + x7 + 5*x9 + x11 + 4*x13 + x15 = 26)
    (d4 : 10*x0 + x2 + 4*x4 + x6 + 5*x8 + x10 + 4*x12 + x14 = 26)
    (large : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ 3) :
    False := by
  omega

/-- H = [8, 10, 11, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 = 11)
    (d0 : 3*x4 + 5*x5 + 5*x6 + 5*x7 + 5*x8 = 16)
    (d1 : x0 + x1 + 7*x2 + 7*x3 + x5 + x6 + 2*x7 + 2*x8 = 20)
    (d2 : 8*x0 + 8*x1 + 2*x2 + 2*x3 + x4 + 3*x5 + 3*x6 + 2*x7 + 2*x8 = 22)
    (d3 : x1 + x3 + 3*x4 + x6 + x8 = 26)
    (d4 : x0 + x2 + 3*x4 + x5 + x7 = 26)
    (large : x0 + x1 + x2 + x3 ≤ 3) :
    False := by
  omega

/-- H = [8, 10, 12, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 = 11)
    (d0 : 3*x4 + 5*x5 + 5*x6 + 5*x7 + 5*x8 = 16)
    (d1 : x0 + x1 + 7*x2 + 7*x3 + x5 + x6 + 2*x7 + 2*x8 = 20)
    (d2 : 9*x1 + 3*x3 + 2*x4 + 4*x6 + 3*x8 = 24)
    (d3 : 9*x0 + 3*x2 + 2*x4 + 4*x5 + 3*x7 = 24)
    (d4 : 3*x4 = 26)
    (large : x0 + x1 + x2 + x3 ≤ 3) :
    False := by
  omega

/-- H = [8, 11, 11, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile16 (x0 x1 x2 x3 x4 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 = 11)
    (d0 : 3*x2 + 5*x3 + 5*x4 = 16)
    (d1 : 2*x0 + 8*x1 + x2 + 2*x3 + 3*x4 = 22)
    (d2 : 8*x0 + 2*x1 + x2 + 3*x3 + 2*x4 = 22)
    (d3 : 2*x2 = 24)
    (d4 : 3*x2 = 26)
    (large : x0 + x1 ≤ 3) :
    False := by
  omega

/-- H = [8, 11, 12, 12, 12]. Variables index legal vertex rows in lexicographic order. -/
theorem profile17 (x0 : Nat)
    (card : x0 = 11)
    (d0 : 3*x0 = 16)
    (d1 : x0 = 22)
    (d2 : 2*x0 = 24)
    (d3 : 2*x0 = 24)
    (d4 : 2*x0 = 24)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [9, 9, 11, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile18 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 11)
    (d0 : x5 + x6 + x7 + x8 + 6*x9 + 6*x10 + 6*x11 + 6*x12 = 18)
    (d1 : x1 + x2 + 6*x3 + 6*x4 + 6*x7 + 6*x8 + x11 + x12 = 18)
    (d2 : 2*x0 + 8*x1 + 8*x2 + 3*x3 + 3*x4 + 8*x5 + 8*x6 + 2*x7 + 2*x8 + 3*x9 + 3*x10 + 2*x11 + 2*x12 = 22)
    (d3 : 4*x0 + x2 + x4 + x6 + x8 + x10 + x12 = 26)
    (d4 : 4*x0 + x1 + x3 + x5 + x7 + x9 + x11 = 26)
    (large : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 ≤ 3) :
    False := by
  omega

/-- H = [9, 9, 12, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile19 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 11)
    (d0 : x5 + x6 + x7 + x8 + 6*x9 + 6*x10 + 6*x11 + 6*x12 = 18)
    (d1 : x1 + x2 + 6*x3 + 6*x4 + 6*x7 + 6*x8 + x11 + x12 = 18)
    (d2 : 3*x0 + 9*x2 + 4*x4 + 9*x6 + 3*x8 + 4*x10 + 3*x12 = 24)
    (d3 : 3*x0 + 9*x1 + 4*x3 + 9*x5 + 3*x7 + 4*x9 + 3*x11 = 24)
    (d4 : 4*x0 = 26)
    (large : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 ≤ 3) :
    False := by
  omega

/-- H = [9, 10, 10, 13, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile20 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 = 11)
    (d0 : x5 + x6 + x7 + x8 + 4*x9 + 6*x10 + 6*x11 + 6*x12 + 6*x13 = 18)
    (d1 : x0 + 2*x1 + 2*x2 + 7*x3 + 7*x4 + x5 + x6 + 7*x7 + 7*x8 + x10 + x11 + 2*x12 + 2*x13 = 20)
    (d2 : x0 + 7*x1 + 7*x2 + 2*x3 + 2*x4 + 7*x5 + 7*x6 + x7 + x8 + 2*x10 + 2*x11 + x12 + x13 = 20)
    (d3 : 4*x0 + x2 + x4 + x6 + x8 + 3*x9 + x11 + x13 = 26)
    (d4 : 4*x0 + x1 + x3 + x5 + x7 + 3*x9 + x10 + x12 = 26)
    (large : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x10 + x11 + x12 + x13 ≤ 3) :
    False := by
  omega

/-- H = [9, 10, 11, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile21 (x0 x1 x2 x3 x4 x5 x6 x7 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = 11)
    (d0 : x3 + x4 + 4*x5 + 6*x6 + 6*x7 = 18)
    (d1 : x0 + 2*x1 + 7*x2 + x3 + 7*x4 + x6 + 2*x7 = 20)
    (d2 : 2*x0 + 8*x1 + 3*x2 + 8*x3 + 2*x4 + x5 + 3*x6 + 2*x7 = 22)
    (d3 : 3*x0 + 2*x5 = 24)
    (d4 : 4*x0 + 3*x5 = 26)
    (large : x1 + x2 + x3 + x4 + x6 + x7 ≤ 3) :
    False := by
  omega

/-- H = [9, 10, 12, 12, 12]. Variables index legal vertex rows in lexicographic order. -/
theorem profile22 (x0 x1 : Nat)
    (card : x0 + x1 = 11)
    (d0 : 4*x1 = 18)
    (d1 : x0 = 20)
    (d2 : 3*x0 + 2*x1 = 24)
    (d3 : 3*x0 + 2*x1 = 24)
    (d4 : 3*x0 + 2*x1 = 24)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [9, 11, 11, 11, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile23 (x0 x1 : Nat)
    (card : x0 + x1 = 11)
    (d0 : 4*x1 = 18)
    (d1 : 2*x0 + x1 = 22)
    (d2 : 2*x0 + x1 = 22)
    (d3 : 2*x0 + x1 = 22)
    (d4 : 4*x0 + 3*x1 = 26)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [9, 11, 11, 12, 12]. Variables index legal vertex rows in lexicographic order. -/
theorem profile24 (x0 x1 : Nat)
    (card : x0 + x1 = 11)
    (d0 : 4*x1 = 18)
    (d1 : 2*x0 + x1 = 22)
    (d2 : 2*x0 + x1 = 22)
    (d3 : 3*x0 + 2*x1 = 24)
    (d4 : 3*x0 + 2*x1 = 24)
    (large : 0 ≤ 3) :
    False := by
  omega

/-- H = [10, 10, 10, 12, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile25 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 = 11)
    (d0 : x4 + x5 + x6 + 2*x7 + 2*x8 + 5*x9 + 7*x10 + 7*x11 = 20)
    (d1 : 5*x3 + x4 + 2*x5 + 7*x6 + x7 + 7*x8 + x10 + 2*x11 = 20)
    (d2 : 5*x2 + x4 + 7*x5 + 2*x6 + 7*x7 + x8 + 2*x10 + x11 = 20)
    (d3 : 2*x0 + 7*x1 + 2*x2 + 2*x3 + 3*x4 + 2*x9 = 24)
    (d4 : 8*x0 + 3*x1 + 3*x2 + 3*x3 + 4*x4 + 3*x9 = 26)
    (large : x0 + x1 + x5 + x6 + x7 + x8 + x10 + x11 ≤ 3) :
    False := by
  omega

/-- H = [10, 10, 11, 11, 13]. Variables index legal vertex rows in lexicographic order. -/
theorem profile26 (x0 x1 x2 x3 x4 x5 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 = 11)
    (d0 : x4 + 5*x5 = 20)
    (d1 : 5*x3 + x4 = 20)
    (d2 : x0 + x1 + 6*x2 + x3 + 2*x4 + x5 = 22)
    (d3 : x0 + 6*x1 + x2 + x3 + 2*x4 + x5 = 22)
    (d4 : 8*x0 + 3*x1 + 3*x2 + 3*x3 + 4*x4 + 3*x5 = 26)
    (large : x0 + x1 + x2 ≤ 3) :
    False := by
  omega

/-- H = [10, 10, 11, 12, 12]. Variables index legal vertex rows in lexicographic order. -/
theorem profile27 (x0 x1 x2 x3 x4 x5 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 = 11)
    (d0 : x4 + 5*x5 = 20)
    (d1 : 5*x3 + x4 = 20)
    (d2 : x0 + x1 + 6*x2 + x3 + 2*x4 + x5 = 22)
    (d3 : 2*x0 + 7*x1 + 2*x2 + 2*x3 + 3*x4 + 2*x5 = 24)
    (d4 : 7*x0 + 2*x1 + 2*x2 + 2*x3 + 3*x4 + 2*x5 = 24)
    (large : x0 + x1 + x2 ≤ 3) :
    False := by
  omega

/-- H = [10, 11, 11, 11, 12]. Variables index legal vertex rows in lexicographic order. -/
theorem profile28 (x0 x1 x2 x3 x4 x5 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 = 11)
    (d0 : x4 + 5*x5 = 20)
    (d1 : x0 + x1 + x2 + 6*x3 + 2*x4 + x5 = 22)
    (d2 : x0 + x1 + 6*x2 + x3 + 2*x4 + x5 = 22)
    (d3 : x0 + 6*x1 + x2 + x3 + 2*x4 + x5 = 22)
    (d4 : 7*x0 + 2*x1 + 2*x2 + 2*x3 + 3*x4 + 2*x5 = 24)
    (large : x0 + x1 + x2 + x3 ≤ 3) :
    False := by
  omega

/-- H = [11, 11, 11, 11, 11]. Variables index legal vertex rows in lexicographic order. -/
theorem profile29 (x0 x1 x2 x3 x4 x5 : Nat)
    (card : x0 + x1 + x2 + x3 + x4 + x5 = 11)
    (d0 : x0 + x1 + x2 + x3 + 2*x4 + 6*x5 = 22)
    (d1 : x0 + x1 + x2 + 6*x3 + 2*x4 + x5 = 22)
    (d2 : x0 + x1 + 6*x2 + x3 + 2*x4 + x5 = 22)
    (d3 : x0 + 6*x1 + x2 + x3 + 2*x4 + x5 = 22)
    (d4 : 6*x0 + x1 + x2 + x3 + 2*x4 + x5 = 22)
    (large : x0 + x1 + x2 + x3 + x5 ≤ 3) :
    x0 + x1 + x2 + x3 + x5 = 0 := by
  omega

end Erdos132.TwelveHistogramIncidence
#print axioms Erdos132.TwelveHistogramIncidence.profile00
#print axioms Erdos132.TwelveHistogramIncidence.profile01
#print axioms Erdos132.TwelveHistogramIncidence.profile02
#print axioms Erdos132.TwelveHistogramIncidence.profile03
#print axioms Erdos132.TwelveHistogramIncidence.profile04
#print axioms Erdos132.TwelveHistogramIncidence.profile05
#print axioms Erdos132.TwelveHistogramIncidence.profile06
#print axioms Erdos132.TwelveHistogramIncidence.profile07
#print axioms Erdos132.TwelveHistogramIncidence.profile08
#print axioms Erdos132.TwelveHistogramIncidence.profile09
#print axioms Erdos132.TwelveHistogramIncidence.profile10
#print axioms Erdos132.TwelveHistogramIncidence.profile11
#print axioms Erdos132.TwelveHistogramIncidence.profile12
#print axioms Erdos132.TwelveHistogramIncidence.profile13
#print axioms Erdos132.TwelveHistogramIncidence.profile14
#print axioms Erdos132.TwelveHistogramIncidence.profile15
#print axioms Erdos132.TwelveHistogramIncidence.profile16
#print axioms Erdos132.TwelveHistogramIncidence.profile17
#print axioms Erdos132.TwelveHistogramIncidence.profile18
#print axioms Erdos132.TwelveHistogramIncidence.profile19
#print axioms Erdos132.TwelveHistogramIncidence.profile20
#print axioms Erdos132.TwelveHistogramIncidence.profile21
#print axioms Erdos132.TwelveHistogramIncidence.profile22
#print axioms Erdos132.TwelveHistogramIncidence.profile23
#print axioms Erdos132.TwelveHistogramIncidence.profile24
#print axioms Erdos132.TwelveHistogramIncidence.profile25
#print axioms Erdos132.TwelveHistogramIncidence.profile26
#print axioms Erdos132.TwelveHistogramIncidence.profile27
#print axioms Erdos132.TwelveHistogramIncidence.profile28
#print axioms Erdos132.TwelveHistogramIncidence.profile29

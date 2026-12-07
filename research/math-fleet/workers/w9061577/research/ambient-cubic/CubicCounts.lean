import Mathlib

namespace W9061577.CubicCounts

-- Natural-number codes are coefficients in the basis 1,t,t² over F₅.
def pack (a b c : Nat) : Nat := a%5 + 5*(b%5) + 25*(c%5)
def sub (x y : Nat) : Nat :=
  pack (x%5 + 4*(y%5)) ((x/5)%5 + 4*((y/5)%5)) ((x/25)%5 + 4*((y/25)%5))

-- In degrees two and three the defining equations are t²=2 and t³=t+3.
def mul (d x y : Nat) : Nat :=
  let a := x%5
  let b := (x/5)%5
  let c := (x/25)%5
  let u := y%5
  let v := (y/5)%5
  let w := (y/25)%5
  let t₀ := a*u
  let t₁ := a*v+b*u
  let t₂ := a*w+b*v+c*u
  let t₃ := b*w+c*v
  let t₄ := c*w
  if d=1 then t₀%5 else if d=2 then pack (t₀+2*t₂) t₁ 0
  else pack (t₀+3*t₃) (t₁+t₃+3*t₄) (t₂+t₄)

def images (d : Nat) (affine : Bool) : List Nat :=
  (List.range (5^d)).map fun x =>
    let c := mul d (mul d x x) x
    if affine then sub c x else c

def histogram (xs : List Nat) : Array Nat :=
  ((List.range xs.length).map fun i => xs.count i).toArray

def affineRow (v : Array Nat) (i : Nat) : Nat :=
  v.getD i 0 * ((List.range v.size).map fun j =>
    v.getD j 0 * v.getD (sub (sub 3 i) j) 0).sum

def infinity (v : Array Nat) : Nat :=
  ((List.range v.size).map fun i => v.getD i 0 * v.getD (sub 4 i) 0).sum + v.getD 4 0

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem quadratic_irreducibility_check : ∀ t : ZMod 5, t^2 ≠ 2 := by decide
theorem cubic_irreducibility_check : ∀ t : ZMod 5, t^3-t ≠ 3 := by decide

private def ai1 : List Nat := [0,0,1,4,0]
private def ah1 : Array Nat := #[3,1,0,0,1]
private theorem aimages1 : images 1 true = ai1 := by decide
private theorem ahist1 : histogram ai1 = ah1 := by decide

private def ci1 : List Nat := [0,1,3,2,4]
private def ch1 : Array Nat := #[1,1,1,1,1]
private theorem cimages1 : images 1 false = ci1 := by decide
private theorem chist1 : histogram ci1 = ch1 := by decide

theorem infinity5 : infinity (histogram (images 1 false)) = 6 := by
  simpa only [cimages1,chist1] using (show infinity ch1 = 6 by decide)

private theorem r1_0 : ([0,1,2,3,4] : List Nat).map (affineRow ah1) = [3,1,0,0,6] := by decide
theorem affine5 : ((List.range 5).map (affineRow (histogram (images 1 true)))).sum = 10 := by
  have ranges : List.range 5 = ([0,1,2,3,4] : List Nat) := by decide
  simpa only [aimages1,ahist1,ranges,r1_0] using
    (show ([3,1,0,0,6] : List Nat).sum = 10 by decide)

private def ai2 : List Nat := [0,0,1,4,0,5,21,18,17,24,20,4,19,16,1,5,4,14,11,1,20,6,13,12,9]
private def ah2 : Array Nat := #[3,3,0,0,3,2,1,0,0,1,0,1,1,1,1,0,1,1,1,1,2,1,0,0,1]
private theorem aimages2 : images 2 true = ai2 := by decide
private theorem ahist2 : histogram ai2 = ah2 := by decide

private def ci2 : List Nat := [0,1,3,2,4,10,2,20,20,3,5,10,1,4,10,20,15,1,4,15,15,2,5,5,3]
private def ch2 : Array Nat := #[1,3,3,3,3,3,0,0,0,0,3,0,0,0,0,3,0,0,0,0,3,0,0,0,0]
private theorem cimages2 : images 2 false = ci2 := by decide
private theorem chist2 : histogram ci2 = ch2 := by decide

theorem infinity25 : infinity (histogram (images 2 false)) = 36 := by
  simpa only [cimages2,chist2] using (show infinity ch2 = 36 by decide)

private theorem r2_0 : ([0,1,2,3,4,5,6,7] : List Nat).map (affineRow ah2) = [51,51,0,0,96,34,17,0] := by decide
private theorem r2_8 : ([8,9,10,11,12,13,14,15] : List Nat).map (affineRow ah2) = [0,27,0,27,22,22,22,0] := by decide
private theorem r2_16 : ([16,17,18,19,20,21,22,23] : List Nat).map (affineRow ah2) = [27,22,22,22,34,17,0,0] := by decide
private theorem r2_24 : ([24] : List Nat).map (affineRow ah2) = [27] := by decide
theorem affine25 : ((List.range 25).map (affineRow (histogram (images 2 true)))).sum = 540 := by
  have ranges : List.range 25 = ([0,1,2,3,4,5,6,7] : List Nat) ++ ([8,9,10,11,12,13,14,15] : List Nat) ++ ([16,17,18,19,20,21,22,23] : List Nat) ++ ([24] : List Nat) := by decide
  simpa only [aimages2,ahist2,ranges,List.map_append,r2_0,r2_8,r2_16,r2_24] using
    (show ([51,51,0,0,96,34,17,0,0,27,0,27,22,22,22,0,27,22,22,22,34,17,0,0,27] : List Nat).sum = 540 by decide)

private def ai3 : List Nat := [0,0,1,4,0,3,93,39,112,68,9,64,100,28,89,21,66,102,25,91,2,87,43,116,62,9,29,95,43,14,66,34,28,54,108,21,82,54,58,95,102,56,26,38,63,112,89,82,122,30,42,122,103,31,12,91,122,59,73,115,53,55,123,98,106,76,84,3,114,13,48,52,2,24,64,113,18,124,27,33,107,91,6,3,78,54,17,41,2,71,77,49,57,32,95,64,35,82,96,33,21,16,112,55,101,43,120,33,73,66,28,92,117,104,99,9,55,97,76,73,89,47,76,102,121]
private def ah3 : Array Nat := #[3,1,3,3,1,0,1,0,0,3,0,0,1,1,1,0,1,1,1,0,0,3,0,0,1,1,1,1,3,1,1,1,1,3,1,1,0,0,1,1,0,1,1,3,0,0,0,1,1,1,0,0,1,1,3,3,1,1,1,1,0,0,1,1,3,0,3,0,1,0,0,1,0,3,0,0,3,1,1,0,0,0,3,0,1,0,0,1,0,3,0,3,1,1,0,3,1,1,1,1,1,1,3,1,1,0,1,1,1,0,0,0,3,1,1,1,1,1,0,0,1,1,3,1,1]
private theorem aimages3 : images 3 true = ai3 := by decide
private theorem ahist3 : histogram ai3 = ah3 := by decide

private def ci3 : List Nat := [0,1,3,2,4,8,99,41,115,72,19,70,112,36,98,11,57,119,43,80,22,83,35,114,56,34,50,122,66,38,96,60,55,82,12,31,118,86,91,109,17,97,68,51,77,7,105,104,15,54,92,48,25,84,61,21,28,111,101,49,113,116,30,6,40,16,20,65,27,52,93,123,74,67,108,63,94,71,100,107,62,47,88,81,32,14,78,103,85,5,42,110,24,120,39,9,106,29,44,102,121,117,89,33,75,23,76,10,26,45,13,53,79,87,58,124,46,64,69,37,59,18,73,95,90]
private def ch3 : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private theorem cimages3 : images 3 false = ci3 := by decide
private theorem chist3 : histogram ci3 = ch3 := by decide

theorem infinity125 : infinity (histogram (images 3 false)) = 126 := by
  simpa only [cimages3,chist3] using (show infinity ch3 = 126 by decide)

private theorem r3_0 : ([0,1,2,3,4,5,6,7] : List Nat).map (affineRow ah3) = [363,121,333,753,111,0,106,0] := by decide
private theorem r3_8 : ([8,9,10,11,12,13,14,15] : List Nat).map (affineRow ah3) = [0,393,0,0,116,136,116,0] := by decide
private theorem r3_16 : ([16,17,18,19,20,21,22,23] : List Nat).map (affineRow ah3) = [111,116,136,0,0,393,0,0] := by decide
private theorem r3_24 : ([24,25,26,27,28,29,30,31] : List Nat).map (affineRow ah3) = [131,131,126,131,438,131,131,126] := by decide
private theorem r3_32 : ([32,33,34,35,36,37,38,39] : List Nat).map (affineRow ah3) = [131,438,131,116,0,0,116,136] := by decide
private theorem r3_40 : ([40,41,42,43,44,45,46,47] : List Nat).map (affineRow ah3) = [0,131,121,393,0,0,0,111] := by decide
private theorem r3_48 : ([48,49,50,51,52,53,54,55] : List Nat).map (affineRow ah3) = [116,136,0,0,131,121,393,393] := by decide
private theorem r3_56 : ([56,57,58,59,60,61,62,63] : List Nat).map (affineRow ah3) = [146,131,126,131,0,0,131,121] := by decide
private theorem r3_64 : ([64,65,66,67,68,69,70,71] : List Nat).map (affineRow ah3) = [393,0,393,0,106,0,0,131] := by decide
private theorem r3_72 : ([72,73,74,75,76,77,78,79] : List Nat).map (affineRow ah3) = [0,393,0,0,363,131,121,0] := by decide
private theorem r3_80 : ([80,81,82,83,84,85,86,87] : List Nat).map (affineRow ah3) = [0,0,393,0,106,0,0,131] := by decide
private theorem r3_88 : ([88,89,90,91,92,93,94,95] : List Nat).map (affineRow ah3) = [0,393,0,363,131,121,0,438] := by decide
private theorem r3_96 : ([96,97,98,99,100,101,102,103] : List Nat).map (affineRow ah3) = [131,131,126,131,126,131,393,146] := by decide
private theorem r3_104 : ([104,105,106,107,108,109,110,111] : List Nat).map (affineRow ah3) = [131,0,116,136,116,0,0,0] := by decide
private theorem r3_112 : ([112,113,114,115,116,117,118,119] : List Nat).map (affineRow ah3) = [363,131,121,111,116,136,0,0] := by decide
private theorem r3_120 : ([120,121,122,123,124] : List Nat).map (affineRow ah3) = [126,131,393,146,131] := by decide
theorem affine125 : ((List.range 125).map (affineRow (histogram (images 3 true)))).sum = 16375 := by
  have ranges : List.range 125 = ([0,1,2,3,4,5,6,7] : List Nat) ++ ([8,9,10,11,12,13,14,15] : List Nat) ++ ([16,17,18,19,20,21,22,23] : List Nat) ++ ([24,25,26,27,28,29,30,31] : List Nat) ++ ([32,33,34,35,36,37,38,39] : List Nat) ++ ([40,41,42,43,44,45,46,47] : List Nat) ++ ([48,49,50,51,52,53,54,55] : List Nat) ++ ([56,57,58,59,60,61,62,63] : List Nat) ++ ([64,65,66,67,68,69,70,71] : List Nat) ++ ([72,73,74,75,76,77,78,79] : List Nat) ++ ([80,81,82,83,84,85,86,87] : List Nat) ++ ([88,89,90,91,92,93,94,95] : List Nat) ++ ([96,97,98,99,100,101,102,103] : List Nat) ++ ([104,105,106,107,108,109,110,111] : List Nat) ++ ([112,113,114,115,116,117,118,119] : List Nat) ++ ([120,121,122,123,124] : List Nat) := by decide
  simpa only [aimages3,ahist3,ranges,List.map_append,r3_0,r3_8,r3_16,r3_24,r3_32,r3_40,r3_48,r3_56,r3_64,r3_72,r3_80,r3_88,r3_96,r3_104,r3_112,r3_120] using
    (show ([363,121,333,753,111,0,106,0,0,393,0,0,116,136,116,0,111,116,136,0,0,393,0,0,131,131,126,131,438,131,131,126,131,438,131,116,0,0,116,136,0,131,121,393,0,0,0,111,116,136,0,0,131,121,393,393,146,131,126,131,0,0,131,121,393,0,393,0,106,0,0,131,0,393,0,0,363,131,121,0,0,0,393,0,106,0,0,131,0,393,0,363,131,121,0,438,131,131,126,131,126,131,393,146,131,0,116,136,116,0,0,0,363,131,121,111,116,136,0,0,126,131,393,146,131] : List Nat).sum = 16375 by decide)

end W9061577.CubicCounts

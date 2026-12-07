prelude
import Init.Data.Nat.Bitwise.Basic
import Init.Data.List.Lemmas
import Init.Omega
import Init.TacticsExtra

private def primes23 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def stripDiv (d : Nat) : Nat → Nat → Nat → Nat
  | 0, x, acc => x * acc
  | fuel + 1, x, acc =>
    if x % d == 0 then stripDiv d fuel (x / d) (acc * d) else acc

private def stripRem (d : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    if x % d == 0 then stripRem d fuel (x / d) else x

private def phiLoop : List Nat → Nat → Nat → Nat
  | [], x, acc => if x == 1 then acc else acc * (x - 1)
  | d :: ds, x, acc =>
    if x % d == 0 then
      let r := stripRem d 10 x
      let pk := stripDiv d 10 x 1
      phiLoop ds r (acc * (pk / d * (d - 1)))
    else phiLoop ds x acc

private def cap : Nat := (1 <<< 1000001) - 1

private def rangeMask : Nat := ((1 <<< 999999) - 1) <<< 2

private def addLayerAux (m1 m2 : Nat) (f : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, a1, a2 => (a1, a2)
  | k + 1, a1, a2 =>
    let g := f k
    if g ≤ 1000000 then
      let s1 := (m1 <<< g) &&& cap
      let s2 := (m2 <<< g) &&& cap
      addLayerAux m1 m2 f k (a1 ||| s1) (a2 ||| s2 ||| (a1 &&& s1))
    else
      addLayerAux m1 m2 f k a1 a2

private def addLayer (f : Nat → Nat) (bound : Nat) (p : Nat × Nat) : Nat × Nat :=
  addLayerAux p.1 p.2 f bound 0 0

private def fx (x : Nat) : Nat := x ^ 4

private def fz (z : Nat) : Nat := (z + 1) * (z + 2) / 2

private def fy (y : Nat) : Nat := (y + 1) * phiLoop primes23 (y + 1) 1

private def m0 : Nat × Nat := (1, 0)

private def m1 : Nat × Nat := addLayer fx 32 m0

private def m2 : Nat × Nat := addLayer fz 1413 m1

private def m3 : Nat × Nat := addLayer fy 827 m2

private def excList : List Nat :=
  [2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285]

private def orBits : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => orBits xs (acc ||| (1 <<< x))

private def excMask : Nat := orBits excList 0

set_option maxRecDepth 8192 in
private theorem masks_ok :
    (let p := m3
     (p.1 &&& rangeMask == rangeMask) &&
     ((p.2 ||| excMask) &&& rangeMask == rangeMask)) = true := by
  decide +kernel

#print axioms masks_ok

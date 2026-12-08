import Mathlib

namespace Erdos132.EightSiteTraceExamples

private abbrev Edge := ℕ × ℕ

private def pairs : List Edge := (List.range 8).flatMap fun i =>
  ((List.range 8).filter (fun j => decide (i < j))).map (fun j => (i,j))

private def tag (equilateral : Bool) (e : Edge) : ℕ :=
  if e == (0,1) || e == (2,3) then 0
  else if e == (4,5) || e == (6,7) then 1
  else if equilateral && (e == (0,2) || e == (0,4) || e == (2,4)) then 2
  else 3 + 8 * e.1 + e.2

private def testTable (eqTri : Bool) (sq : Edge → ℤ × ℤ) : Bool :=
  let rows := pairs.map (fun e => (tag eqTri e, sq e))
  rows.all fun a => rows.all fun b => (a.1 == b.1) == (a.2 == b.2)

private structure Quad where
  x : ℤ
  b : ℤ
  y : ℤ
  d : ℤ

private def dyadicSite : ℕ → Quad
  | 0 => ⟨0,0,0,0⟩
  | 1 => ⟨2216,0,0,0⟩
  | 2 => ⟨100*2216,0,17*2216,0⟩
  | 3 => ⟨100*2216+1551,7,17*2216-33,47⟩
  | 4 => ⟨1000*2216,0,-43*2216,0⟩
  | 5 => ⟨1010*2216,0,-43*2216,0⟩
  | 6 => ⟨10000*2216,0,263*2216,0⟩
  | _ => ⟨10000*2216+15510,-70,263*2216-330,-470⟩

private def dyadicSq (e : Edge) : ℤ × ℤ := Id.run do
  let a := dyadicSite e.1
  let b := dyadicSite e.2
  let x := a.x - b.x
  let u := a.b - b.b
  let y := a.y - b.y
  let v := a.d - b.d
  return (x*x + 161*u*u + 7*(y*y + 161*v*v), 2*x*u + 14*y*v)

private def equilateralSite : ℕ → ℤ × ℤ × ℤ
  | 0 => (0,0,0)
  | 1 => (432,0,0)
  | 2 => (100*432,0,0)
  | 3 => (100*432-189,81,0)
  | 4 => (50*432,0,50*432)
  | 5 => (60*432,0,50*432)
  | 6 => (10000*432,263*432,0)
  | _ => (10000*432-3040,263*432+640,0)

private def equilateralSq (e : Edge) : ℤ × ℤ := Id.run do
  let a := equilateralSite e.1
  let b := equilateralSite e.2
  let x := a.1 - b.1
  let y := a.2.1 - b.2.1
  let z := a.2.2 - b.2.2
  return (x*x + 23*y*y + 3*z*z, 2*y*z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem dyadic_distance_classes : testTable false dyadicSq = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem equilateral_distance_classes : testTable true equilateralSq = true := by decide

#print axioms dyadic_distance_classes
#print axioms equilateral_distance_classes
end Erdos132.EightSiteTraceExamples

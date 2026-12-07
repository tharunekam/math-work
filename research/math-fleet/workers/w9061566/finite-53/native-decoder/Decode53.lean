import SparseRows
import SpectralTable

/-! Executable row decoder for the non-lifted 53-point certificate. -/

namespace Erdos28.Sparse53

structure Tables where
  fiveWeight : ℕ → ℤ
  fivePhase : ℕ → ℤ
  fiveFeature : ℕ → ℕ → ℤ
  spectral : ℕ → SpectralTable.Data

inductive Axis | sum | diff
deriving Repr, DecidableEq

inductive Side | lower | upper
deriving Repr, DecidableEq

inductive Tag
  | card | one (s : ℕ) | parity (s : ℕ) | mass | dmass | odd | m1 | m2
  | quad (h j : ℕ)
  | fixed (axis : Axis) (index : ℕ)
  | pair (axis : Axis) (index : ℕ) (side : Side) (mask : ℕ)
  | five (center : List ℤ)
  | spectrum (index : ℕ) (center : ℤ)
deriving Repr, DecidableEq

def admissible (s j : ℕ) : Bool := decide
  (j ≤ s+1 ∧ j ≤ 657-s ∧ (s ≤ 328 → 0 < j) ∧ (s%2=1 → j%2=0) ∧
   (s=0 → j=1) ∧ (s=1 → j=2) ∧ (s=2 → j%2=1))

def block (start count : ℕ) (f : ℕ → Form) : Form :=
  (List.range count).flatMap (fun i => f (start+i))

def siteForm (s : ℕ) (f : ℕ → ℤ) : Form :=
  block 0 8 (fun j => if admissible s j then [(.site s j, f j)] else [])

def sumForm (f : ℕ → ℤ) : Form :=
  block 0 657 (fun s => siteForm s (fun j => (j : ℤ)*f s))

def members (f : ℕ → ℤ) : Form := block 0 329 (fun a => [(.member a,f a)])

def differences (f : ℕ → ℤ) : Form := block 1 328 (fun h => [(.diff h,f h)])

structure Offset where
  bitIndex : ℕ
  a : ℕ
  b : ℕ
  mult : ℤ
deriving Repr

def offsets : Axis → ℕ → List Offset
  | .sum,s => (List.range (s/2+1-(s-328))).map (fun i =>
      let a := s-328+i
      ⟨i,a,s-a,if 2*a=s then 1 else 2⟩)
  | .diff,h => (List.range (329-h)).map (fun i => ⟨i,i,i+h,1⟩)

def fiberForm (axis : Axis) (index : ℕ) (weight : ℤ) : Form :=
  match axis with
  | .sum => siteForm index (fun r => (r : ℤ)*weight)
  | .diff => [(.diff index,weight)]

def fixedAtom (p : Offset) : Form :=
  if p.a<2 then (if p.b<2 then [] else [(.member p.b,p.mult)])
  else if p.b<2 then [(.member p.a,p.mult)] else []

def fixedCharge (p : Offset) : ℤ := if p.a<2 ∧ p.b<2 then -p.mult else 0

def pairAtom (side : Side) (mask : ℕ) (p : Offset) : Form :=
  match side with
  | .lower =>
    if p.a=p.b then [(.member p.a,p.mult)] else
      if mask.testBit p.bitIndex then [(.member p.a,p.mult),(.member p.b,p.mult)] else []
  | .upper => [(.member (if mask.testBit p.bitIndex then p.a else p.b),-p.mult)]

def pairCharge (side : Side) (mask : ℕ) (p : Offset) : ℤ :=
  match side with
  | .upper => 0
  | .lower => if p.a ≠ p.b ∧ mask.testBit p.bitIndex = true then p.mult else 0

def centerDot (t : Tables) (center : List ℤ) (a : ℕ) : ℤ :=
  ((List.range 5).map (fun i => center[i]! * t.fiveFeature i a)).sum

def decode (t : Tables) : Tag → Row
  | .card => ⟨members (fun _ => 1),53⟩
  | .one s => ⟨siteForm s (fun _ => 1),1⟩
  | .parity s => ⟨siteForm s (fun r => ((r%2 : ℕ) : ℤ)) ++ [(.member (s/2),-1)],0⟩
  | .mass => ⟨sumForm (fun _ => 1),2809⟩
  | .dmass => ⟨differences (fun _ => 1),1378⟩
  | .odd => ⟨sumForm (fun s => ((s%2 : ℕ) : ℤ)) ++
      differences (fun h => -2*((h%2 : ℕ) : ℤ)),0⟩
  | .m1 => ⟨sumForm (fun s => (s : ℤ)) ++ members (fun a => -106*(a : ℤ)),0⟩
  | .m2 => ⟨sumForm (fun s => (s : ℤ)^2) ++ differences (fun h => 2*(h : ℤ)^2) ++
      members (fun a => -212*(a : ℤ)^2),0⟩
  | .quad h j => ⟨[(.diff h,2*(j : ℤ)+1),(.square h,-1)],(j : ℤ)*((j : ℤ)+1)⟩
  | .fixed axis index =>
    let ps := offsets axis index
    ⟨ps.flatMap fixedAtom ++ fiberForm axis index (-1),(ps.map fixedCharge).sum⟩
  | .pair axis index side mask =>
    let ps := offsets axis index
    ⟨ps.flatMap (pairAtom side mask) ++ fiberForm axis index
      (match side with | .lower => -1 | .upper => 1),(ps.map (pairCharge side mask)).sum⟩
  | .five center =>
    ⟨sumForm t.fivePhase ++ differences (fun h => -2*t.fiveWeight h) ++
      members (fun a => 2*centerDot t center a),
      t.fiveWeight 0*53-(10474637-5926)*2809+((List.range 5).map (fun i => center[i]! ^ 2)).sum⟩
  | .spectrum index y =>
    let d := t.spectral index
    ⟨sumForm (fun s => -d.sumWeight s) ++ differences (fun h => -2*d.diffWeight h) ++
      members (fun a => 4*y*d.feature a),d.diffWeight 0*53+2*y^2+d.slack*2809⟩

def objective : Form :=
  block 0 657 (fun s => siteForm s (fun r => -(r : ℤ)^2)) ++
    block 1 328 (fun h => [(.square h,2)])

def lo (i : ℕ) : ℤ := if i<2 then 1 else 0

def hi (i : ℕ) : ℤ :=
  if i<5585 then 1 else
  if i<5914 then (min 53 (329-(i-5585)) : ℕ) else
  if i<6243 then ((min 53 (329-(i-5914)) : ℕ) : ℤ)^2 else 0

abbrev Record := Tag × ℤ

def weighted (t : Tables) (r : Record) : Weighted := ⟨decode t r.1,r.2⟩

end Erdos28.Sparse53

import Init
import C00PrimitiveGuard

namespace VegaInvariantSubdivision
open VegaC00Primitive
noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

def atIndex {α : Type} (x : Quad α) : Nat → α
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d

def tabulate {α : Type} (f : Nat → α) : Quad α :=
  ⟨f 0, f 1, f 2, f 3⟩

abbrev Mass := Quad Nat

structure Cell where
  den : Nat
  vertices : Quad Mass

def root : Cell :=
  ⟨4, ⟨⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,4,0⟩, ⟨0,0,0,1⟩⟩⟩

def child (c : Cell) (i j replaceAt : Nat) : Cell :=
  ⟨2*c.den, tabulate fun k => tabulate fun t =>
    if k = replaceAt then
      atIndex (atIndex c.vertices i) t + atIndex (atIndex c.vertices j) t
    else 2 * atIndex (atIndex c.vertices k) t⟩

def weight (w : Mass) : Nat → Nat
  | 0 => w.a | 1 => w.b | 2 => w.b | 3 => w.a | 4 => w.c
  | 5 => w.d | 6 => w.d | 7 => w.b | 8 => w.d | 9 => w.d
  | 10 => w.b | 11 => w.a | 12 => w.a | _ => 0

def mass (w : Mass) (mask : Nat) : Nat :=
  tabulateSum 13 fun v => choose (bit mask v) (weight w v)

def checkCoords (mask p : Nat) : Bool :=
  both (Nat.ble mask 8191) (both (Nat.ble p 12) (no (bit mask p)))

def fits (w : Mass) (den mask p : Nat) : Bool :=
  let f := 2 * mass w mask
  both (Nat.ble f den) (Nat.ble den (f + 2 * weight w p))

def selector (w : Mass) (den mask p : Nat) : Nat → Nat :=
  let residual := den - 2 * mass w mask
  fun v => if v = p then residual else choose (bit mask v) (2 * weight w v)

def bilinear (x y : Nat → Nat) : Nat :=
  tabulateSum 13 fun i => x i * tabulateSum 13 (fun j => choose (bit (rowMask i) j) (y j))

def allFit (c : Cell) (mask p : Nat) : Bool :=
  both (checkCoords mask p) (every 4 fun i => fits (atIndex c.vertices i) c.den mask p)

def independent (mask : Nat) : Bool :=
  every 13 fun i => every 13 fun j =>
    no (both (bit mask i) (both (bit mask j) (bit (rowMask i) j)))

def l1 (w u : Mass) (scale : Nat) : Nat :=
  let dist := fun a b : Nat => (scale*a-b) + (b-scale*a)
  4 * dist w.a u.a + 4 * dist w.b u.b + dist w.c u.c + 4 * dist w.d u.d

inductive Choice where
  | average
  | heavy (mask : Nat)
  | policy (mask pivot : Nat)
  | transfer (mask pivot : Nat)

def verify (c : Cell) : Choice → Bool
  | .average => both (allFit c 368 9) (allFit c 428 10)
  | .heavy m =>
    both (Nat.ble m 8191) (both (independent m)
      (every 4 fun i => Nat.ble c.den (2 * mass (atIndex c.vertices i) m)))
  | .policy m p =>
    let atVertex := fun i => selector (atIndex c.vertices i) c.den m p
    both (allFit c m p) (every 4 fun i => every (i+1) fun j =>
      Nat.ble (20 * bilinear (atVertex i) (atVertex j) + 1) (3*c.den*c.den))
  | .transfer m p =>
    let w := tabulate fun t => tabulateSum 4 (fun i => atIndex (atIndex c.vertices i) t)
    let den := 4*c.den
    let z := 2*den
    let x := selector w den m p
    let e := bilinear x x
    both (checkCoords m p) (both (fits w den m p) (every 4 fun i =>
      Nat.ble (160 * (e + l1 (atIndex c.vertices i) w 4 * z) + 1) (6*z*z)))

/-- Typed certificate of a complete partition by original, feasible witness checks. -/
inductive Covered : Cell → Prop where
  | leaf (c : Cell) (q : Choice) (valid : verify c q = true) : Covered c
  | bisect (c : Cell) (i j : Nat) (ordered : Nat.ble (i+1) j = true)
      (bounded : Nat.ble j 3 = true)
      (left : Covered (child c i j i)) (right : Covered (child c i j j)) : Covered c

end
end VegaInvariantSubdivision

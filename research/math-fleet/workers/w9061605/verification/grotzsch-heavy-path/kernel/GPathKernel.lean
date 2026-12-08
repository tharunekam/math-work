import Init

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace GPathKernel

structure Capacity where
  scale : Nat
  terms : List (Nat × Nat)
structure Action where
  mask : Nat
  pivot : Nat
  weight : Nat
  lower : Capacity
  upper : Capacity
structure Cell where
  scale : Nat
  products : List (Nat × Nat × Nat)
  actions : List Action

abbrev Row := List Int
def vertices : List Nat := List.range 11
def edges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(0,4),
  (1,5),(4,5),(0,6),(2,6),(1,7),(3,7),(2,8),(4,8),(0,9),(3,9),
  (5,10),(6,10),(7,10),(8,10),(9,10)]
def independentMasks : List Nat := [165,297,330,360,417,594,660,676,720,834,992,1029,1033,1034,1042,1044]
def bit (m i : Nat) : Int := if m.testBit i then 1 else 0
def one (i j : Nat) : Int := if i = j then 1 else 0
def vector (f : Nat → Int) : Row := vertices.map f
def base : List Row :=
  (vertices.map (fun i => vector (one i))) ++
  (independentMasks.map fun m => vector (fun i => 2 - 5 * bit m i)) ++
  [vector (fun i => 2 * bit 643 i - 1), vector (fun i => one 0 i - one 1 i)]
def independentCheck : Bool :=
  independentMasks.all fun m => edges.all fun e => !(m.testBit e.1 && m.testBit e.2)
theorem independent_check : independentCheck = true := by decide +kernel

def pairCoeff (f g : Nat → Int) (i j : Nat) : Int :=
  if i = j then f i * g i else f i * g j + f j * g i

def taken (a : Action) (v i : Nat) : Int :=
  if v = a.pivot then 1 - 2 * bit a.mask i
  else 2 * bit a.mask v * one v i

def twiceEnergy (a : Action) (i j : Nat) : Int :=
  (edges.map fun e => pairCoeff (taken a e.1) (taken a e.2) i j).sum

def entry (rows : List Row) (r i : Nat) : Int := (rows[r]!).getD i 0

def checkCap (rows : List Row) (c : Capacity) (target : Nat → Int) : Bool :=
  decide (0 < c.scale) && c.terms.all (fun t => decide (t.1 < rows.length)) &&
  vertices.all fun i => decide (
    (c.terms.map (fun t => (t.2 : Int) * entry rows t.1 i)).sum ≤ (c.scale : Int) * target i)

def checkAction (rows : List Row) (a : Action) : Bool :=
  decide (a.mask < 2048 ∧ a.pivot < 11 ∧ 0 < a.weight) && !(a.mask.testBit a.pivot) &&
  checkCap rows a.lower (fun i => 1 - 2 * bit a.mask i) &&
  checkCap rows a.upper (fun i => 2 * bit a.mask i + 2 * one a.pivot i - 1)

def checkCoeff (rows : List Row) (c : Cell) (i j : Nat) : Bool :=
  let energy := (c.actions.map fun a => (a.weight : Int) * twiceEnergy a i j).sum
  let products := (c.products.map fun t =>
    (t.2.2 : Int) * pairCoeff (entry rows t.1) (entry rows t.2.1) i j).sum
  decide (25 * (energy + products) ≤ 2 * (c.scale : Int) * (if i = j then 1 else 2))

def check (rows : List Row) (c : Cell) : Bool :=
  decide (0 < c.scale ∧ (c.actions.map Action.weight).sum = c.scale) &&
  c.products.all (fun t => decide (t.1 ≤ t.2.1 ∧ t.2.1 < rows.length)) &&
  c.actions.all (checkAction rows) &&
  vertices.all fun i => vertices.all fun j => decide (j < i) || checkCoeff rows c i j

inductive Cover : List Row → Prop
  | terminal {rows : List Row} (c : Cell) (h : check rows c = true) : Cover rows
  | split {rows : List Row} (a : Row) (h : a.length = 11)
      (ge : Cover (rows ++ [a])) (le : Cover (rows ++ [a.map Int.neg])) : Cover rows

end GPathKernel

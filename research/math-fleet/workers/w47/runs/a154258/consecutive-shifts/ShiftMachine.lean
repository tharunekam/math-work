module
prelude
public import Init.Omega
public import Init.Data.List.Lemmas
public import Init.Data.List.Sort
@[expose] public section

namespace SunA154258.ConsecutiveShifts.Machine

structure Carry where
  u : Int
  v : Int
  linear : Nat
  stage : Nat
  phase : Nat
  deriving DecidableEq, Inhabited

def init : Carry := ⟨0,0,0,0,0⟩

def move (i d : Nat) (z : Carry) : List Carry := Id.run do
  let ls : List (Nat × Int) := if z.linear == 0 then [(0,0),(if i%3 == 0 then 1 else 2,5)] else [(z.linear,0)]
  let ts : List (Nat × Nat × Int) := match z.stage with
    | 0 => if i%2 == 1 then [(0,0,0),(1,(i-1)/2,1)] else [(0,0,0)]
    | 1 => [(2,z.phase,0)]
    | 2 => [(3,z.phase,1)]
    | _ => [(3,z.phase,0)]
  let mut ret := []
  for l in ls do
    for t in ts do
      let w := z.u + z.v + 5*(d:Int) - l.2 - t.2.2
      unless (17 ≤ w && 17 ≤ z.u) || (w ≤ -17 && z.u ≤ -17) do
        ret := ⟨w,z.u,l.1,t.1,t.2.1⟩ :: ret
  return ret

def correction (k : Nat) : Int := if k%2 == 0 then 2 else -2

def hit (j : Nat) (z : Carry) : Bool :=
  z.stage == 3 && z.linear != 0 && (z.linear == 2 || z.phase%3 != 0) &&
  z.u + z.v + correction z.phase == -5*(j:Int)

def squareHit (z : Carry) : Bool :=
  z.stage == 3 && z.linear == 0 && z.phase%3 != 0 && z.u + z.v + correction z.phase == 0

/-- The tag gives the significant binary suffix while its length is at most three.
    Zero denotes leading zeros; 8 denotes a longer word. -/
def nextTag (a d : Nat) := min 8 (2*a+d)

def small (tag : Nat) : Nat := match tag with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 4 | _ => 5

def verifiesEnd (tag : Nat) (states : List Carry) : Bool := Id.run do
  let m := small tag
  let four := (List.range 4).all (fun j => states.any (hit j))
  let five := four && states.any (hit 4)
  let six := five && states.any (hit 5)
  let seven := six && states.any (hit 6)
  let expectedFour := m == 2 || m == 3 || m == 4 || (5 ≤ m && states.any squareHit)
  return (four == expectedFour) && (five == (m == 2 || m == 3)) && (six == (m == 2)) && !seven

def pack (x : Carry) : Nat :=
  (((((x.u+42).toNat*85+(x.v+42).toNat)*3+x.linear)*4+x.stage)*6)+x.phase

def unpack (z : Nat) : Carry :=
  ⟨((z/6120:Int)-42), (((z/72)%85:Int)-42), (z/24)%3, (z/6)%4, z%6⟩

def base : Nat := 524288

/-- The terminal sentinel 1 preserves zeros in the least significant packed slot. -/
def encode : List Nat → Nat
  | [] => 1
  | a :: l => a + base*encode l

def decode (n : Nat) : Nat → List Nat
  | 0 => []
  | fuel+1 => if n == 1 then [] else n%base :: decode (n/base) fuel
termination_by fuel => fuel

def validSet (l : List Carry) : Bool :=
  l.all fun x => pack x < base && unpack (pack x) == x

def successors (i d : Nat) (s : List Carry) : List Carry := s.foldr (fun c rest => move i d c ++ rest) []

/-- Sorted insertion with duplicate suppression. Structural recursion computes in the kernel. -/
def insertKey (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a < b then a :: b :: bs else if a = b then b :: bs else b :: insertKey a bs

def normalized (s : List Carry) : Nat :=
  encode (s.foldr (fun c ks => insertKey (pack c) ks) [])

def nodeKey (phase tag set : Nat) := phase + 12*(tag + 9*set)

def node (r : Nat) : Nat × Nat × List Carry :=
  (r%12, (r/12)%9, (decode (r/108) 37).map unpack)

def nodeValid (r : Nat) : Bool :=
  let (i,tag,st) := node r
  nodeKey i tag (normalized st) == r

def endOK (r : Nat) : Bool :=
  let (i,tag,st) := node r
  i != 1 || verifiesEnd tag st

def outgoing (r d : Nat) : List Carry :=
  let (i,_,st) := node r
  successors i d st

def nextKey (r d : Nat) : Nat :=
  let (i,tag,_) := node r
  nodeKey ((i+11)%12) (nextTag tag d) (normalized (outgoing r d))

/-- The actual natural-number keys of both successors are compared exactly.
    The two round-trip checks reject any loss in the carry storage format. -/
def checkRow (r r0 r1 : Nat) : Bool :=
  nodeValid r && endOK r && validSet (outgoing r 0) && validSet (outgoing r 1) &&
    (r0 == nextKey r 0) && (r1 == nextKey r 1)

theorem row_edges (r a b : Nat) (h : checkRow r a b = true) :
    endOK r = true ∧ nextKey r 0 = a ∧ nextKey r 1 = b := by
  simp only [checkRow, Bool.and_eq_true_iff, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.2.symm, h.2.symm⟩

def walk : Nat → List Bool → Nat
  | r, [] => r
  | r, b :: w => walk (nextKey r (if b then 1 else 0)) w

theorem closed_walk {size : Nat} (keys next0 next1 : Fin size → Nat)
    (valid : ∀ i, checkRow (keys i) (next0 i) (next1 i) = true)
    (closed0 : ∀ i, ∃ j, keys j = next0 i) (closed1 : ∀ i, ∃ j, keys j = next1 i)
    (i : Fin size) (w : List Bool) : endOK (walk (keys i) w) = true := by
  induction w generalizing i with
  | nil => exact (row_edges _ _ _ (valid i)).1
  | cons b w ih =>
    obtain ⟨_,h0,h1⟩ := row_edges _ _ _ (valid i)
    cases b with
    | false =>
      obtain ⟨j,hj⟩ := closed0 i
      change endOK (walk (nextKey (keys i) 0) w) = true
      rw [h0, ← hj]
      exact ih j
    | true =>
      obtain ⟨j,hj⟩ := closed1 i
      change endOK (walk (nextKey (keys i) 1) w) = true
      rw [h1, ← hj]
      exact ih j

#print axioms closed_walk
end SunA154258.ConsecutiveShifts.Machine

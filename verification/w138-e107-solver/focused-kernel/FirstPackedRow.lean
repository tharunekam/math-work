prelude
import Init.Data.Array.Basic
import Init.Data.List.Range
import Init.Data.List.Erase
import Init.Data.Nat.Bitwise.Basic
import Init.Tactics
namespace W138Parallel
def mask : Nat := 2^128-1
def rd (s v : Nat) := (s >>> (128*v)) &&& mask
def add (s v bits : Nat) := if bits = 0 then s else s ||| ((bits &&& mask) <<< (128*v))
def meet (s : Nat) : List Nat → Nat → Nat
  | [], h => h
  | v::vs, h => meet s vs (h &&& rd s v)
def seedRow (bit : Nat) : List Nat → Nat → Nat
  | [], s => s
  | v::c, s => seedRow bit c (add s v (2^bit))
def seedAll (db : Nat → List Nat) (a : Nat) : List Nat → Nat → Nat
  | [], s => s
  | q::qs, s => seedAll db a qs (seedRow q (db (a+q)) s)
def propagate (opp : Nat → Nat) (old : Nat) (c : List Nat) (allowed : Nat) :
    List Nat → Nat → Nat
  | [], acc => acc
  | v::vs, acc =>
    propagate opp old c allowed vs (add acc (opp v) (meet old (c.erase v) allowed))
abbrev State := Nat × Nat
def step (db : Nat → List Nat) (opp : Nat → Nat) (a n j : Nat) (s : State) : State :=
  let gate := (2^n - 1) <<< (j+1-a)
  let c := db j
  (propagate opp s.1 c gate c s.1, s.2 ||| meet s.1 c gate)
def pass (db : Nat → List Nat) (opp : Nat → Nat) (a n : Nat) :
    List Nat → State → State
  | [], s => s
  | j::js, s => pass db opp a n js (step db opp a n j s)
def rounds (db : Nat → List Nat) (opp : Nat → Nat) (a n : Nat) (pool : List Nat) :
    Nat → State → State
  | 0, s => s
  | r+1, s => if s.2 &&& (2^n-1) = 2^n-1 then s
               else rounds db opp a n pool r (pass db opp a n pool s)
def bits (db : Nat → List Nat) (opp : Nat → Nat) (a n nvars fuel : Nat) (pool : List Nat) :=
  let start := seedAll db a (List.range n) (nvars-nvars)
  (rounds db opp a n pool fuel (start, 0)).2
abbrev GroupOK (db : Nat → List Nat) (opp : Nat → Nat) (a n nvars fuel : Nat) (pool : List Nat) :=
  bits db opp a n nvars fuel pool &&& (2^n-1) = 2^n-1
end W138Parallel
namespace Bench
def b0 : Array (List Nat) := #[[676,679,692],[677],[678],[692]]
def db (i : Nat) := (b0).getD (i%32) []
def opp (l : Nat) := if l%2 = 0 then l+1 else l-1
def pins : List Nat := [0,1,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : W138Parallel.GroupOK db opp 3 1 1334 32 pins := by decide +kernel
#print axioms checked
end Bench

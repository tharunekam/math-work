import Std.Tactic.BVDecide.LRAT.Checker

/-! Indexed local 139-site constraints and a sequential at-most-twelve counter, with explicit physical color units. -/
namespace Green17FirstZero
open Std.Tactic.BVDecide.LRAT

inductive Atom
  | cell (n : Nat)
  | count (length level : Nat)
  | top
  | bot
  deriving DecidableEq

abbrev Clause := List (Atom × Bool)
def address : Atom → Nat
  | .cell n => n
  | .top => 1949
  | .bot => 1950
  | .count i k => if k=0 then 1949 else if i=0 then 1950 else 139+(i-1)*13+(k-1)

def pos (x : Atom) : Atom × Bool := (x,true)
def neg (x : Atom) : Atom × Bool := (x,false)
def geometry (m : Nat) (color : Bool) : List Clause :=
  (List.range (138/m)).flatMap fun d =>
    (List.range (139-m*(d+1))).map fun a =>
      (List.range (m+1)).map fun j => (.cell (a+j*(d+1)),color)

def transition (i k : Nat) : List Clause :=
  let a := Atom.count (i-1) k
  let b := Atom.count (i-1) (k-1)
  let z := Atom.count i k
  let x := Atom.cell (i-1)
  [[neg a,pos z],[neg x,neg b,pos z],[neg z,pos a,pos x],[neg z,pos a,pos b]]

def transitions : List Clause :=
  (List.range 139).flatMap fun i => (List.range 13).flatMap fun k => transition (i+1) (k+1)

def widths : List (Nat × Nat) := [(17,1),(34,2),(51,3),(62,4),(73,5),(85,6),(102,8)]

def window (s w k b : Nat) : Clause :=
  [neg (.count s k),pos (if k+b≤13 then .count (s+w) (k+b) else .bot)]

def intervals : List Clause :=
  widths.flatMap fun wb => (List.range (140-wb.1)).flatMap fun s =>
    (List.range 13).map fun k => window s wb.1 k wb.2

def pattern16 : List Nat := [0,16,33,38,55,62,71,84,88,93,107,122]
def pattern17 : List Nat := [0,17,32,46,51,55,68,77,84,101,106,123]
def block (p : List Nat) : Clause := p.map (fun x => neg (.cell x))

def context (second : Nat) : List Clause :=
  [[pos .top],[neg .bot],[neg (.count 139 13)],[pos (.cell 0)],[neg (.cell 138)]] ++
  (List.range (second-1)).map (fun x => [neg (.cell (x+1))]) ++ [[pos (.cell second)]] ++
  (if second=16 then [block pattern16] else if second=17 then [block pattern17] else [])

def symbolic (second : Nat) (withWindows : Bool) : List Clause :=
  geometry 2 false ++ geometry 16 true ++ transitions ++
    (if withWindows then intervals else []) ++ context second

def encode (c : Clause) : List (Nat × Bool) := c.map (fun l => (address l.1,l.2))
def keep (c : List (Nat × Bool)) : Bool := !(c.any fun l => c.contains (l.1,!l.2))
def source (second : Nat) (withWindows : Bool) : Std.Sat.CNF Nat :=
  ⟨(((symbolic second withWindows).map encode).filter keep).toArray⟩

def digits (bits n : Nat) : List Nat :=
  let rec unpack : Nat → Nat → List Nat
    | 0, _ => []
    | k+1, u => (u%(2^bits)) :: unpack k (u/(2^bits))
  unpack (n.log2/bits) n

def literal (n : Nat) : Int := if n%2=0 then Int.ofNat (n/2) else -(Int.ofNat (n/2))
def action (line : Nat × Nat) : IntAction :=
  let hints:=(digits 20 line.2).toArray
  if line.1=1 then .addEmpty 0 hints else .addRup 0 ((digits 12 line.1).map literal).toArray hints
def expand (blocks : Array (Array (Nat × Nat))) : Array IntAction :=
  blocks.foldl (fun s block => s ++ block.map action) #[]

end Green17FirstZero

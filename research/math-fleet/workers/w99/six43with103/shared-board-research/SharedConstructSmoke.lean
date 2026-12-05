prelude
import Std.Data.HashMap.Basic
import Init.Data.List.Sort.Basic
namespace BudgetWalk
structure Key where
 N : Nat
 t : Nat
 O : List Nat
structure Board where a : Nat
structure RowData where valid : Bool
namespace Market
structure Trace where
 key : Key
 low : Nat
 high : Nat
 v : Nat
 exactFlag : Bool
 picks : List Nat
def make (_ : Nat → RowData) (_ : List Trace) : Board := ⟨0⟩
namespace Rebate
structure Pair where a : Nat
structure Claim where
 b : Nat
 cutoff : Nat
 exactProduct : Bool
 picks : List Nat
structure Trace where
 key : Key
 low : Nat
 high : Nat
 v : Nat
 exactFlag : Bool
 bills : List Pair
 picks : List Nat
 joinParent : Bool
inductive TreeTrace where
 | node (r : Trace) (children : List TreeTrace)
def exploreGuided (_ : Nat → RowData) (_ : Nat → Nat → List Nat → Bool)
    (d N t : Nat) (O : List Nat) (z : Nat) : TreeTrace × Nat :=
  (.node ⟨⟨N,t,O⟩,d,0,0,false,[],[],false⟩ [],z)
namespace Shared
inductive Routes where
  | nil
  | node (floor index : Nat) (claim : Claim) (discounts : List Pair) (children siblings : Routes)


structure Parts where
  key : Key
  boards : List Board
  routes : Routes


def flatten : Nat → TreeTrace → List Trace
  | 0, .node r _ => [r]
  | n+1, .node r cs => r :: cs.flatMap (flatten n)

def chunks (cap : Nat) (xs : List Trace) : List (List Trace) := Id.run do
  let mut done : Array (List Trace) := #[]
  let mut part : Array Trace := #[]
  for x in xs do
    if part.size=cap then
      done := done.push part.toList
      part := #[]
    part := part.push x
  if 0<part.size then done := done.push part.toList
  return done.toList

abbrev Index := Std.HashMap (Nat × Nat × List Nat) (Nat × Nat)

def routes (ix : Index) : Nat → List TreeTrace → Routes
  | 0,_ => .nil
  | n+1,ts => ts.foldr (fun t rest => match t with
    | .node r kids =>
      let pos := ix.getD (r.key.N,r.key.t,r.key.O) (0,0)
      .node r.key.N pos.1 ⟨pos.2,r.v,r.exactFlag,r.picks⟩ r.bills (routes ix n kids) rest) .nil

def certificate (pool : Nat → RowData) (cut : Nat → Nat → List Nat → Bool)
    (cap N t : Nat) (O : List Nat) (guide : Nat) : Parts := Id.run do
  let tree := (exploreGuided pool cut 48 N t O guide).1
  let xs := flatten 48 tree
  let kinds := xs.partition (fun r => decide r.key.O.Nodup)
  let plans := chunks cap kinds.1 ++ chunks cap kinds.2
  let mut bs : Array Board := #[]
  let mut ix : Index := {}
  for chunk in plans do
    let rs := chunk.mergeSort (fun a b => a.high ≤ b.high)
    let mut lane := 0
    for r in rs do
      ix := ix.insert (r.key.N,r.key.t,r.key.O) (bs.size,lane)
      lane := lane+1
    bs := bs.push (Market.make pool (rs.map (fun r => ⟨r.key,r.low,r.high,r.v,r.exactFlag,r.picks⟩)))
  return ⟨⟨N,t,O⟩,bs.toList,routes ix 49 [tree]⟩
#print axioms certificate
end Shared
end Rebate
end Market
end BudgetWalk

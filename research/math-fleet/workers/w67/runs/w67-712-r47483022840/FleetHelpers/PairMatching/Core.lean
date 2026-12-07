prelude
import Init.Core
import Init.Data.Array.Basic
import Init.Data.List.Range
import Init.Data.Nat.Bitwise.Basic
namespace FleetHelpers.PairMatching
noncomputable section
def weight : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => w%2 + weight n (w/2)
def regular (row : List Nat) : Bool :=
  row.length == 18 && (row.map (weight 18)).foldl (·+·) 0 == 162
def rows : List (List Nat) → Bool
  | [] => true
  | x::xs => regular x && rows xs
def bad (links : List (List Nat)) (p : Nat × Nat) : Bool :=
  let w := weight 18 ((links.getD p.1 []).getD p.2 0)
  p.1 < p.2 && p.2 < 18 && w != 9 && w != 10
def apart (p q : Nat × Nat) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2
def disjointThree (links : List (List Nat)) (p q r : Nat × Nat) : Bool :=
  apart p q && apart p r && apart q r && bad links p && bad links q && bad links r
end
end FleetHelpers.PairMatching

import Init

/-! Exact arithmetic replay of the sparse mod-9 linear contradiction.
The encoded field operations are reduced polynomial operations over F3.
This module checks the concrete coefficient certificate, not the general
characteristic-zero realization or field axioms. -/
namespace Erdos132.F81ModNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def digit (n k : Nat) : Int := Int.ofNat (n / 3^k % 3)

def encode (u : Nat → Int) : Nat :=
  (u 0 % 3).toNat + 3 * (u 1 % 3).toNat +
    9 * (u 2 % 3).toNat + 27 * (u 3 % 3).toNat

def fadd (a b : Nat) : Nat := encode (fun k => digit a k + digit b k)
def fsub (a b : Nat) : Nat := encode (fun k => digit a k - digit b k)

def conv (u v : Nat → Int) (k : Nat) : Int :=
  (List.range 4).foldl
    (fun s i => if i ≤ k ∧ k-i < 4 then s + u i * v (k-i) else s) 0

-- z^4 = 1-z, z^5 = z-z^2, z^6 = z^2-z^3.
def reduced (u v : Nat → Int) (k : Nat) : Int :=
  match k with
  | 0 => conv u v 0 + conv u v 4
  | 1 => conv u v 1 - conv u v 4 + conv u v 5
  | 2 => conv u v 2 - conv u v 5 + conv u v 6
  | 3 => conv u v 3 - conv u v 6
  | _ => 0

def fmul (a b : Nat) : Nat := encode (reduced (digit a) (digit b))

def xs : List Nat := [71,4,26,56,20,55,16,80,10,64,8,76,63,18,47,7,79]
def ys : List Nat := [56,40,47,71,59,70,22,8,34,13,80,76,12,57,26,79,7]
def palette : List Nat := [1,2,42,43,44,75,76,77]

def dx (i j : Nat) : Nat := fsub xs[i]! xs[j]!
def dy (i j : Nat) : Nat := fsub ys[i]! ys[j]!
def norm (i j : Nat) : Nat := fmul (dx i j) (dy i j)

def carry (i j k : Nat) : Int :=
  digit (norm i j) k -
    reduced (fun l => digit xs[i]! l - digit xs[j]! l)
      (fun l => digit ys[i]! l - digit ys[j]! l) k

def rhs (i j : Nat) : Nat := encode (fun k => carry i j k / 3)

def row (i j k : Nat) : Nat :=
  if k = 2*i then dy i j
  else if k = 2*j then fsub 0 (dy i j)
  else if k = 2*i+1 then dx i j
  else if k = 2*j+1 then fsub 0 (dx i j)
  else if k = 42 then rhs i j
  else if 34 ≤ k ∧ k < 42 then
    if norm i j = palette[k-34]! then 2 else 0
  else 0

def cert : List (Nat × Nat × Nat) :=
  [(0,1,44),(0,2,2),(0,3,76),(0,4,44),(0,5,1),(0,7,2),
   (0,8,1),(0,10,1),(1,4,75),(1,5,76),(1,7,2),(1,8,77),
   (1,10,44),(2,3,1),(2,5,2),(2,7,44),(2,8,2),(2,10,1)]

def sumColumn (k : Nat) : Nat :=
  cert.foldl (fun s t =>
    let (i,j,a) := t
    fadd s (fmul a (row i j k))) 0

def edges : List (Nat × Nat) :=
  (List.range 17).flatMap (fun i =>
    ((List.range 17).filter (fun j => decide (i < j))).map (fun j => (i,j)))

theorem exact_sparse_contradiction :
    (List.range 43).map sumColumn = List.replicate 42 0 ++ [2] := by
  decide

theorem exact_carry_divisibility :
    edges.all (fun e => (List.range 4).all (fun k => carry e.1 e.2 k % 3 == 0)) = true := by
  decide

theorem exact_norm_histogram :
    palette.map (fun r => (edges.filter (fun e => norm e.1 e.2 == r)).length) =
      [19,6,19,18,18,20,18,18] := by
  decide

#print axioms exact_sparse_contradiction
#print axioms exact_carry_divisibility
#print axioms exact_norm_histogram

end Erdos132.F81ModNine

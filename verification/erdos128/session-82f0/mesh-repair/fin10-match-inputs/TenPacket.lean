import Mathlib

/-! Ten-vertex endpoint half catalogues. Every coordinate is in units of 1/15360.
Positive integer mixtures certify all 55 coefficients of the interpolated cost. -/
namespace W160TenPacket

class Catalogue where
  halves : Array (ℕ × ℕ)

abbrev bank [Catalogue] : Array (ℕ × ℕ) := Catalogue.halves

def digit (v i : ℕ) : ℕ := (v >>> (14*i)) % 16384
def selected (v i : ℕ) : ℕ := (v >>> (18*i)) % 262144

def at10 (f : ℕ → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

def neighbors : Array ℕ := #[896, 832, 672, 592, 392, 324, 170, 85, 51, 15]

def neighbor (v i : ℕ) : ℕ := at10 fun j => if (neighbors[i]!).testBit j then digit v j else 0

variable [Catalogue]

def bankOK (i : ℕ) : Bool :=
  let b := bank[i]!
  decide (at10 (digit b.1) = 7680) &&
    (List.range 10).all (fun j => decide (digit b.2 j = neighbor b.1 j))

def policyOK (weights : Array ℕ) (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1) && (List.range 10).all (fun i =>
    let k := selected p.2 i
    decide (k < bank.size) && (List.range 10).all (fun j =>
      decide (digit (bank[k]!).1 j ≤ digit weights[i]! j)))

def cross (x y : ℕ) : ℕ := at10 fun i => digit (bank[x]!).1 i * digit (bank[y]!).2 i

def leafOK (weights : Array ℕ) (policies : List (ℕ × ℕ)) : Bool :=
  let total := policies.foldl (fun a p => a+p.1) 0
  decide (0 < total) && policies.all (policyOK weights) &&
    (List.range 10).all (fun i => (List.range (10-i)).all (fun off =>
      let j := i+off
      let cost := policies.foldl (fun a p => a + p.1*cross (selected p.2 i) (selected p.2 j)) 0
      decide (25*cost ≤ 235929600*total)))

end W160TenPacket

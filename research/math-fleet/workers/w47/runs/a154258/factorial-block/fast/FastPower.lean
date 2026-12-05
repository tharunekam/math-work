module

prelude
public import Init.Data.List.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace A154258.Block.Lucas.Fast

/-- A bounded little-endian binary expansion.  Its decoded value is checked with each use. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n =>
    if n = 0 then [] else (decide (n % 2 ≠ 0)) :: bits k (n / 2)

def decode : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * decode bs + (if b then 1 else 0)

def squareAndMultiply (p a : Nat) : List Bool → Nat
  | [] => 1
  | b :: bs =>
    let x := squareAndMultiply p a bs
    if b then x*x*a % p else x*x % p

def check (p a e : Nat) (one : Bool) : Bool :=
  let bs := bits 132 e
  decide (decode bs = e) && (decide (squareAndMultiply p a bs % p = 1) == one)

end A154258.Block.Lucas.Fast

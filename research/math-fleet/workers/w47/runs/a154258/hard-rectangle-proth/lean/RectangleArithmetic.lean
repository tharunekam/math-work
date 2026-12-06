module
prelude
public import Init.Omega
public import Init.Data.List.Lemmas
public import Init.Data.Array.Lemmas

@[expose] public section
namespace SunA154258.HardRectangle

def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | k+1 => let z := fibPair k; (z.2,z.1+z.2)

def fastFib (k : Nat) := (fibPair k).1

def squares (modulus x : Nat) : Nat → Nat
  | 0 => x % modulus
  | r+1 => let y := squares modulus x r; y*y % modulus

def covered (n s t d : Nat) : Bool :=
  let f := fastFib s
  let g := fastFib t
  let residual := n - (f+g*g)
  (f%2==0 && g%2==0) || (2≤d && d<residual && residual%d==0)

end SunA154258.HardRectangle

module
prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.List.Lemmas
public import Init.Omega
public import Init.WFTactics

@[expose] public section
namespace WitegForest

/-- Exact nonnegative fraction. The only subtraction sites in `makeConfig`
check their order before the configuration can be used. -/
structure Fraction where
  num : Nat
  den : Nat

namespace Fraction

def norm (n d : Nat) : Fraction :=
  let g := n.gcd d
  ⟨n/g,d/g⟩

def mul (a b : Fraction) : Fraction := norm (a.num*b.num) (a.den*b.den)
def add (a b : Fraction) : Fraction := norm (a.num*b.den+b.num*a.den) (a.den*b.den)
def sub (a b : Fraction) : Fraction := norm (a.num*b.den-b.num*a.den) (a.den*b.den)
def lt (a b : Fraction) : Bool := a.num*b.den < b.num*a.den
def one : Fraction := ⟨1,1⟩
def product (fs : List Fraction) : Fraction := fs.foldl mul one

end Fraction

end WitegForest

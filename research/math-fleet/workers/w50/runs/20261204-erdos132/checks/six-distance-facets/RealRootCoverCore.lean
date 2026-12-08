import Init

namespace Erdos132.RealRootCover

abbrev Coeffs := List Int
abbrev Bounds := Int × Int

def add : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def scale (a : Int) (p : Coeffs) : Coeffs := p.map (a*·)
def sub (p q : Coeffs) : Coeffs := add p (scale (-1) q)

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def power (p : Coeffs) : Nat → Coeffs
  | 0 => [1]
  | n+1 => mul p (power p n)

def agree (p q : Coeffs) : Bool := (sub p q).all (fun t => t == 0)

/-- This homogeneous lift uses degree equal to the list length, so its recursion
also handles an empty polynomial and arbitrary trailing zero coefficients. -/
def hom : Coeffs → Coeffs → Coeffs → Coeffs
  | [], _, _ => []
  | a :: p, n, d => add (scale a (power d (p.length+1))) (mul n (hom p n d))

def positive : Coeffs → Bool
  | [] => false
  | a::p => decide (0<a) && p.all (fun c => decide (0≤c))

def signed (p : Coeffs) (s : Int) : Bool :=
  decide (s=1 ∨ s= -1) && positive (scale s p)

def gap (p : Coeffs) (den lo hi s : Int) : Bool :=
  signed (hom p [lo,hi] [den,den]) s

def tail (p : Coeffs) (den lo s : Int) : Bool :=
  signed (hom p [lo,1] [den]) s

def addBounds (a b : Bounds) : Bounds := (a.1+b.1,a.2+b.2)

def mulPositiveBounds (lo hi : Int) (b : Bounds) : Bounds :=
  (if b.1<0 then hi*b.1 else lo*b.1, if b.2<0 then lo*b.2 else hi*b.2)

/-- Bounds on P(x) and on (P(x)-P(y))/(x-y), including x=y via its polynomial
extension, for two arguments in a common nonnegative interval. -/
def hornerBounds (lo hi : Int) : Coeffs → Bounds × Bounds
  | [] => ((0,0),(0,0))
  | a::p =>
    let q := hornerBounds lo hi p
    (addBounds (a,a) (mulPositiveBounds lo hi q.1),
     addBounds q.1 (mulPositiveBounds lo hi q.2))

def uniqueGuard (p : Coeffs) (den lo hi : Int) : Bool :=
  let b := (hornerBounds lo hi (hom p [0,1] [den])).2
  decide (0 < b.1 ∨ b.2 < 0)

structure Cell where
  lo : Int
  hi : Int
  isBay : Bool
  sign : Int
  exclusions : List Int

structure Packet where
  den : Int
  inputs : List Coeffs
  carrier : Coeffs
  quotients : List Coeffs
  cells : List Cell
  cutoff : Int
  tailSign : Int

def dividesAll (g : Coeffs) : List Coeffs → List Coeffs → Bool
  | [], [] => true
  | f::fs, q::qs =>
    agree (mul f q) (power (mul g [0,-1,1]) (f.length-1)) && dividesAll g fs qs
  | _, _ => false

def flagCheck (den lo hi : Int) : List Coeffs → List Int → Bool
  | [], [] => true
  | f::fs, s::ss => (s==0 || gap f den lo hi s) && flagCheck den lo hi fs ss
  | _, _ => false

def cellCheck (p : Packet) (c : Cell) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo < c.hi) &&
    (if c.isBay then uniqueGuard p.carrier p.den c.lo c.hi &&
      flagCheck p.den c.lo c.hi p.inputs c.exclusions
     else gap p.carrier p.den c.lo c.hi c.sign)

def partition (p : Packet) (start : Int) : List Cell → Bool
  | [] => decide (start=p.cutoff)
  | c::cs => (decide (start=c.lo) && cellCheck p c) && partition p c.hi cs

def valid (p : Packet) : Bool :=
  (decide (0<p.den) && dividesAll p.carrier p.inputs p.quotients) &&
    (partition p 0 p.cells && tail p.carrier p.den p.cutoff p.tailSign)

end Erdos132.RealRootCover

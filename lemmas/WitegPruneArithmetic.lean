module
prelude
public import Init.Data.List.Basic
public import Init.Data.List.Range
public import Init.Data.List.Nat
public import Init.Data.Nat.Log2
@[expose] public section

/-! Exact cross-product checks for a row of the H3 abundance search. The
terminal list and the per-tag floors are inputs. Repeated terminal factors
are checked once per dyadic floor; no normalization is needed to check an
inequality between positive rational numbers. -/
namespace WitegPruneArithmetic

structure Ratio where
  num : Nat
  den : Nat

namespace Ratio

def one : Ratio := ⟨1,1⟩
def mul (a b : Ratio) : Ratio := ⟨a.num*b.num,a.den*b.den⟩
def add (a b : Ratio) : Ratio := ⟨a.num*b.den + b.num*a.den,a.den*b.den⟩
def sub (a b : Ratio) : Ratio := ⟨a.num*b.den - b.num*a.den,a.den*b.den⟩
def lt (a b : Ratio) : Bool := a.num*b.den < b.num*a.den
def eqv (a b : Ratio) : Bool := a.num*b.den == b.num*a.den
def pos (a : Ratio) : Bool := a.num > 0 && a.den > 0

end Ratio

def target : Ratio := ⟨4196191,4194304⟩
def factor (p : Nat) : Ratio := ⟨p+1,p⟩
def ceiling (p : Nat) : Ratio := ⟨p+1,p-1⟩

structure Header where
  w : Nat
  zExp : Nat
  residue : Bool
  terminals : List Nat
  baseTail : Ratio

/-- Check the cached product of the repeated-prime factors and the omitted
terminal cap, directly against the finite sum in the six-hole program. -/
def checkHeader (h : Header) : Bool :=
  let Z := 2^h.zExp
  let K := max 100 (Z.log2 + 13)
  let I := max 5 ((Z.log2 + 13) / h.w.log2)
  let inv := (List.range (I+1)).foldl
    (fun a i => a.add ⟨1,h.w^i⟩) (⟨0,1⟩ : Ratio)
  let total : Ratio := ⟨h.w,h.w-1⟩
  let raw := ((⟨2*h.w,(h.w-1)*(Z-1)⟩ : Ratio).add
    ((⟨2,1⟩ : Ratio).mul (total.sub inv))).add ((⟨2,2^K⟩ : Ratio).mul inv)
  let correction : Ratio := if h.residue then ⟨1365,1024*Z⟩ else ⟨0,1⟩
  let tail := raw.sub correction
  let fixed := ((factor (2^128)).mul (factor (h.w^32))).mul (factor (Z^2))
  h.w > 1 && Z > 1 && !(total.lt inv) && correction.lt raw && tail.lt Ratio.one &&
    h.baseTail.pos && h.terminals.all (· > 1) &&
    h.baseTail.eqv (fixed.mul ⟨tail.den,tail.den-tail.num⟩)

structure Observation where
  rawExponent : Nat
  ratio : Ratio
  upperLeaf : Bool

structure Block where
  floors : List (Nat × Nat)
  rows : List Observation

structure Level where
  exponent : Nat
  price : Ratio
  blocks : List Block

def checkLower (r : Ratio) : Bool := r.pos && !(r.lt target)

/-- Independently check the gap jump, the lower test, the upper test, and
the cutoff for each claimed expansion. The supplying branch of a floor and
its slab-enumeration proof are separate from these numeric comparisons. -/
def checkObservation (h : Header) (L : Nat) (cap : Ratio) (o : Observation) : Bool :=
  let r := o.ratio
  let lo := r.num*target.den
  let hi := r.den*target.num
  let jump := max (2^o.rawExponent) (2^(1 + lo / (hi-lo)).log2)
  let upper := (r.mul cap).lt target
  let Z := 2^h.zExp
  r.pos && lo < hi && jump == L && upper == o.upperLeaf &&
    (upper || (if h.residue then 2*L ≤ 4*Z-1 else L < Z))

def checkBlock (h : Header) (L : Nat) (price : Ratio) (b : Block) : Bool :=
  let cap := b.floors.foldl (fun v pair => v.mul (ceiling pair.2)) price
  b.floors.all (fun pair => pair.1 > 1 && L ≤ pair.2 && 2*pair.1-1 ≤ pair.2) &&
    b.rows.all (checkObservation h L cap)

def checkLevel (h : Header) (l : Level) : Bool :=
  let L := 2^l.exponent
  let price := h.terminals.foldl (fun v p => if L ≤ p then v.mul (ceiling p) else v) h.baseTail
  l.price.pos && l.price.eqv price && l.blocks.all (checkBlock h L l.price)

def checkedCounts (low : List Ratio) (levels : List Level) : Nat × Nat × Nat :=
  let kept := levels.foldl (fun (acc : Nat × Nat) l =>
    l.blocks.foldl (fun t b => b.rows.foldl (fun u row =>
      if row.upperLeaf then (u.1+1,u.2) else (u.1,u.2+1)) t) acc) (0,0)
  (low.length,kept.1,kept.2)

end WitegPruneArithmetic

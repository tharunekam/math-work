module
prelude
public import Lookup
public import WitegTreeTraversal
public import WitegTagConsume
@[expose] public section

/-! Exact finite search for the even-exponent abundance filter, after witeg4's
`even_abundance.py` (034fdec6eba2c93598a0d676314e1681242430b4). This module
computes and counts each kind of leaf. A cutoff, invalid residual ledger or
insufficient recursion depth is recorded as an unresolved state. -/
namespace WitegForest

abbrev Pair := Nat × Nat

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

def target : Fraction := ⟨4196191,4194304⟩
def factor (n : Nat) : Fraction := ⟨n+1,n⟩
def ceiling (n : Nat) : Fraction := ⟨n+1,n-1⟩

/-- The original unrefined mode, original parity bound, or the finite sum over
six excluded exponents 1, 3, 5, 7, 9 and 11. The latter two use the extended
residue cutoff. -/
inductive Mode where
  | ordinary
  | parity
  | sixHoles

structure Config where
  w : Nat
  Z : Nat
  residue : Bool
  base : Fraction
  terminals : List Nat
  tailCap : Fraction
  valid : Bool

def makeConfig (w zExp : Nat) (mode : Mode) : Config :=
  let residue := match mode with | .ordinary => false | _ => true
  let Z := 2 ^ zExp
  let kmax := max 100 (Z.log2 + 13)
  let imax := max 5 ((Z.log2 + 13) / w.log2)
  let ws := (List.range (imax+1)).map (w ^ ·)
  let inv := ws.foldl (fun acc wi => acc.add ⟨1,wi⟩) (⟨0,1⟩ : Fraction)
  let infinite : Fraction := ⟨w,w-1⟩
  let raw := ((⟨2*w,(w-1)*(Z-1)⟩ : Fraction).add
      ((⟨2,1⟩ : Fraction).mul (infinite.sub inv))).add
      ((⟨2,2^kmax⟩ : Fraction).mul inv)
  let correction : Fraction := match mode with
    | .ordinary => ⟨0,1⟩
    | .parity => ⟨4,3*Z⟩
    | .sixHoles => ⟨1365,1024*Z⟩
  let tail := raw.sub correction
  let valid := w > 1 && Z > 1 && !infinite.lt inv && correction.lt raw && tail.lt Fraction.one
  let terminals := (List.range kmax).flatMap fun j => ws.filterMap fun wi =>
    let p := 2^(j+1)*wi - 1
    if WitegDonorFilter.permitted w p then some p else none
  {w, Z, residue, base := Fraction.product [factor (2^128),factor (w^32),factor (Z^2)],
   terminals, tailCap := ⟨tail.den,tail.den-tail.num⟩, valid}

def terminalCap (c : Config) (L : Nat) : Fraction :=
  c.terminals.foldl (fun acc p => if L ≤ p then acc.mul (ceiling p) else acc) c.tailCap

def candidates (c : Config) (L : Nat) (tags : List Nat) : List Pair :=
  WitegFiniteAbundance.slabCandidates L c.w tags (WitegDonorFilter.permitted c.w)

def leastTag (d : Nat) (tags : List Nat) : Nat :=
  ((tags.filter (fun q => d % q == 0)).min?).getD 0

def capacity (c : Config) (L : Nat) (tags : List Nat) : Fraction :=
  let future := (List.range 6).flatMap fun j => candidates c (L*2^j) tags
  let charged := future.filterMap fun (p,d) =>
    if 1 < d then some (p,leastTag d tags) else none
  Fraction.product (tags.map fun q =>
    let defaultFloor := min (64*L) (2*q*min L c.Z - 1)
    let floor := charged.foldl (fun acc (p,q') => if q == q' then min acc p else acc) defaultFloor
    ceiling (max L (max (2*q-1) floor)))

abbrev Count := WitegTreeTraversal.Count
abbrev consume := WitegTagConsume.consume

structure State where
  lower : Nat
  tags : List Nat
  ratio : Fraction

abbrev Decision := WitegTreeTraversal.Decision State

def dispatch (c : Config) (s : State) : Decision :=
  if !s.ratio.lt target then .lower else
  let L := WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)
  if (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target then .upper
  else if (if c.residue then 2*L > 4*c.Z - 1 else L ≥ c.Z) then .cutoff
  else
    let pool := s.tags.prod
    let choices := WitegFiniteAbundance.admissibleChoices pool (candidates c L s.tags)
    .children (choices.map fun chosen =>
      let left := pool / (chosen.map Prod.snd).prod
      let (remainder, keep) := consume s.tags left
      let ps := chosen.map Prod.fst
      if remainder != 1 then none else
        some ⟨2*L, (ps++keep).mergeSort, s.ratio.mul (Fraction.product (ps.map factor))⟩)

abbrev visit (c : Config) := WitegTreeTraversal.visit (dispatch c)

def searchMode (w zExp : Nat) (mode : Mode) : Count :=
  let cfg := makeConfig w zExp mode
  if cfg.valid then visit cfg (zExp+2) ⟨2048,[31,223,607],Fraction.one⟩ else {unresolved := 1}

/-- Reproduce the two modes in the original Python search. -/
def search (w zExp : Nat) (residue : Bool) : Count :=
  searchMode w zExp (if residue then .parity else .ordinary)

end WitegForest

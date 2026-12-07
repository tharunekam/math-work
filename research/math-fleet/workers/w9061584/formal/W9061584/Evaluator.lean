import W9061584.SearchData

namespace W9061584.Search

def limit : ℕ := 10^21
def primeAt (i : ℕ) : ℕ := primes[i]?.getD 0

/-- Numerator and denominator of the upper abundancy bound for the next r primes. -/
def floorPair (i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | r+1 =>
    let z := floorPair i r
    let p := primeAt (i+r)
    (z.1*p, z.2*(p-1))

def viable (a s i m : ℕ) : Bool :=
  let h := floorPair i m
  decide (a*h.1 < limit ∧ 2*a*h.2 < s*h.1)

def covered (a δ : ℕ) : Bool :=
  (cores δ).any fun k => a % k == 0

/-- Strip all powers of p and accumulate sigma(p^e). none refuses insufficient fuel. -/
def peel (p : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f+1, r, s => if r%p=0 then peel p f (r/p) (s*p+1) else some (r,s)

/-- zero denotes a certified exhaustion of possible small factors, none a table overflow. -/
def smallFactor (r m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, i =>
    let p := primeAt i
    if p < 2 then none else
    if r < p^(max 3 m) then some 0 else
    if r%p=0 then some p else smallFactor r m f (i+1)

def squarefreePairPossible (r z lo : ℕ) : Bool :=
  let b := z-r-1
  if b*b < 4*r then false else
  let D := b*b-4*r
  let q := Nat.sqrt D
  decide (q*q=D ∧ (b-q)%2=0 ∧ lo  ≤  (b-q)/2)

/-- The last cofactor is rejected solely by necessary conditions. -/
def tailReject : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | m+1, r, z, lo =>
    if r < lo^(m+1) ∨ z  ≤  r ∨ r%2=0 then true else
    if m=0 then
      let d := z-r
      let p := (z-1)/d
      if (z-1)%d ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false
    else if m=1 && squarefreePairPossible r z lo then false else
      match smallFactor r (m+1) (primes.size+1) 0 with
      | none => false
      | some 0 => true
      | some p =>
        if p<lo then true else
        match peel p 74 r 1 with
        | none => false
        | some (rest,gs) =>
          if z%gs ≠ 0 then true else tailReject m rest (z/gs) (p+1)

def residueScan (a s δ m lo top step : ℕ) : ℕ → ℕ → Bool
  | 0, r => decide (top < r)
  | fuel+1, r =>
    if top<r then true else
    tailReject m r ((2*a*r+δ)/s) lo &&
      residueScan a s δ m lo top step fuel (r+step)

def crtCheck (a s g m lo top modl : ℕ) (ds : List ℕ) : Bool :=
  let inv := Nat.gcdA (2*a/g) modl
  ds.all fun δ =>
    let r : ℕ := ((-((δ/g : ℕ) : ℤ)*inv) % (modl : ℤ)).toNat
    residueScan a s δ m lo top modl 18 (if r=0 then modl else r)

/-- The continuation accepts larger prefixes with one fewer prime left. -/
def powerScan (cont : ℕ → ℕ → Bool) (p next a s idx left : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, pp, gs =>
    let aa := a*pp
    let ss := s*gs
    if limit ≤ aa ∨ 2*aa ≤ ss ∨ limit ≤ aa*next^left then true else
    (!viable aa ss idx left || cont aa ss) &&
      powerScan cont p next a s idx left f (pp*p) (gs*p+1)

def primeScan (cont : ℕ → ℕ → ℕ → Bool) (a s left : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, i =>
    if primes.size < i+left+1 then false else
    if !viable a s i (left+1) then true else
    let p := primeAt i
    let q := primeAt (i+1)
    powerScan (fun aa ss => cont aa ss (i+1)) p q a s (i+1) left 74 p (p+1) &&
      primeScan cont a s left f (i+1)

/-- A returns the product of earlier prime powers, S their multiplicative divisor sum.
The remaining primes are strictly increasing, with the first at least primeAt i. -/
def verify : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    if limit ≤ a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl ≤ 16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => verify m aa ss j ds) a s m primes.size i

def checkExponent (e : ℕ) : Bool :=
  let a := 3^e
  verify 9 a ((3*a-1)/2) 3 goals

end W9061584.Search

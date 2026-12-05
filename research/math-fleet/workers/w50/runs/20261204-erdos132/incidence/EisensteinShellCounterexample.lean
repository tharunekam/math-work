namespace Erdos132.EisensteinShellCounterexample

structure Site where
  a : Int
  b : Int
  deriving DecidableEq

/-- Coordinates in the basis (1,ω), where ω²+ω+1=0. -/
def sites : List Site := [⟨0,0⟩,⟨3,1⟩,⟨2,3⟩,⟨3,2⟩,⟨1,3⟩]

def normDiff (p q : Site) : Int :=
  let a := p.a - q.a
  let b := p.b - q.b
  a^2 - a*b + b^2

/-- The quotient map modulo the Eisenstein prime (1−ω) sends ω to 1. -/
def residue (p : Site) : Int := (p.a+p.b)%3

def ordered : List (Site × Site) := sites.flatMap fun p => sites.map fun q => (p,q)

def longer (e : Site × Site) : Bool := decide (7 < normDiff e.1 e.2)
def maximum (e : Site × Site) : Bool := decide (normDiff e.1 e.2 = 7)
def cross (e : Site × Site) : Bool := decide (residue e.1 ≠ residue e.2)

/-- At the genuine first ternary split, the largest squared distance across
residue classes has six unordered realizations on five sites. -/
theorem six_of_five :
    sites.Nodup ∧ sites.length = 5 ∧
    (ordered.filter maximum).length = 12 ∧
    (ordered.filter (fun e => maximum e && cross e)).length = 12 ∧
    (ordered.filter longer).length = 2 ∧
    (ordered.filter (fun e => longer e && cross e)).length = 0 ∧
    (ordered.filter (fun e => decide (normDiff e.1 e.2 = 12))).length = 2 := by
  decide

def diamond : List Site := [⟨0,0⟩,⟨1,0⟩,⟨1,1⟩,⟨0,-1⟩]

def diamondPairs := diamond.flatMap fun p => diamond.map fun q => (p,q)

/-- Two equilateral triangles on a common edge already disprove the
ternary shell maximum estimate, with the genuine residue map modulo (1−ω). -/
theorem five_of_four :
    diamond.Nodup ∧ diamond.length=4 ∧
    (diamondPairs.filter (fun e => decide (normDiff e.1 e.2=1) && cross e)).length=10 ∧
    (diamondPairs.filter (fun e => decide (1 < normDiff e.1 e.2) && cross e)).length=0 ∧
    (diamondPairs.filter (fun e => decide (normDiff e.1 e.2=3))).length=2 := by
  decide

end Erdos132.EisensteinShellCounterexample

#print axioms Erdos132.EisensteinShellCounterexample.six_of_five
#print axioms Erdos132.EisensteinShellCounterexample.five_of_four

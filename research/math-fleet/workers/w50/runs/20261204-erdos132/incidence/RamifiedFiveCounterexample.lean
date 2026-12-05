namespace Erdos132.RamifiedFiveCounterexample

/-- Integer coordinates in the basis (1,π), where π²=−5. -/
structure Site where
  a : Int
  b : Int
  deriving DecidableEq

/-- With e=21, u=−6+9π, v=11+8π, the order is u,0,e+u,e,v,e+v. -/
def sites : List Site := [⟨-6,9⟩,⟨0,0⟩,⟨15,9⟩,⟨21,0⟩,⟨11,8⟩,⟨32,8⟩]

def normDiff (p q : Site) : Int := (p.a-q.a)^2+5*(p.b-q.b)^2

/-- Reduction modulo π sends a+bπ to a in the five-element residue field. -/
def grade (p q : Site) : Bool :=
  decide ((p.a-q.a)%5 = 1 ∨ (p.a-q.a)%5 = 4)

def ordered := sites.flatMap fun p => sites.map fun q => (p,q)

theorem seven_at_signed_grade_maximum :
    sites.Nodup ∧ sites.length=6 ∧
    (ordered.filter (fun e => grade e.1 e.2)).length=16 ∧
    (ordered.filter (fun e => grade e.1 e.2 && decide (441 < normDiff e.1 e.2))).length=0 ∧
    (ordered.filter (fun e => grade e.1 e.2 && decide (normDiff e.1 e.2=441))).length=14 ∧
    (ordered.filter (fun e => decide (normDiff e.1 e.2=441))).length=14 ∧
    (ordered.filter (fun e => grade e.1 e.2 && decide (normDiff e.1 e.2=21))).length=2 := by
  decide

end Erdos132.RamifiedFiveCounterexample

#print axioms Erdos132.RamifiedFiveCounterexample.seven_at_signed_grade_maximum

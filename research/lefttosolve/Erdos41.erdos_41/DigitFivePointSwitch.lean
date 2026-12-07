module
prelude
public import Init.Grind
public import Init.Omega
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.DigitFivePointSwitch

/-- Coefficients in the basis a², ab, b². -/
abbrev Q := Int × Int × Int
abbrev Site := Q × Q
abbrev C := Int × Int × Int × Int

inductive Direction where
  | horizontal | vertical | diagonal | slope
  deriving DecidableEq

def left : List Site :=
  [((0,0,0),(0,0,0)),((-1,1,0),(1,-2,1)),((-1,0,0),(0,0,1)),
    ((0,-1,0),(1,-1,1)),((-2,1,0),(1,0,0))]

def right : List Site :=
  [((0,0,0),(1,-2,1)),((-1,1,0),(0,0,0)),((-1,0,0),(1,0,0)),
    ((0,-1,0),(0,0,1)),((-2,1,0),(1,-1,1))]

def coefficients (d : Direction) (p : Site) : C :=
  let x := p.1
  let y := p.2
  match d with
  | .horizontal => (0,x.1,x.2.1,x.2.2)
  | .vertical => (0,y.1,y.2.1,y.2.2)
  | .diagonal => (0,x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
  | .slope => (y.1,x.1+y.2.1,x.2.1+y.2.2,x.2.2)

def quadratic (a b : Int) (q : Q) : Int :=
  q.1*(a*a)+q.2.1*(a*b)+q.2.2*(b*b)

def site (a b : Int) (p : Site) : Int × Int :=
  (quadratic a b p.1,quadratic a b p.2)

def measurement (a b : Int) (d : Direction) (p : Int × Int) : Int :=
  match d with
  | .horizontal => p.1
  | .vertical => p.2
  | .diagonal => p.1+p.2
  | .slope => b*p.1+a*p.2

def evaluate (a b : Int) (d : Direction) (c : C) : Int :=
  match d with
  | .slope => c.1*(a*a*a)+c.2.1*(a*a*b)+c.2.2.1*(a*b*b)+c.2.2.2*(b*b*b)
  | _ => quadratic a b (c.2.1,c.2.2.1,c.2.2.2)

theorem evaluation (a b : Int) (d : Direction) (p : Site) :
    evaluate a b d (coefficients d p)=measurement a b d (site a b p) := by
  cases d <;> dsimp only [evaluate,coefficients,measurement,site,quadratic] <;> grind only

/-- These four finite permutation checks concern symbolic polynomial coefficients
and hence certify all parameter values at once. -/
theorem coefficient_tables (d : Direction) :
    (left.map (coefficients d)).Perm (right.map (coefficients d)) := by
  cases d <;> decide +kernel

/-- Two five-element lists agree in the four rational directions X, Y, X+Y
and X+(a/b)Y, without division or a field axiom in the statement. -/
theorem four_views (a b : Int) (d : Direction) :
    ((left.map (site a b)).map (measurement a b d)).Perm
    ((right.map (site a b)).map (measurement a b d)) := by
  have h := (coefficient_tables d).map (evaluate a b d)
  simpa only [List.map_map,Function.comp_def,evaluation] using h

/-- With a negative slope the two multisets are genuinely different, including
all coincidences internal to either side. -/
theorem different (a b : Int) (ha : a<0) (hb : 0<b) :
    ¬(left.map (site a b)).Perm (right.map (site a b)) := by
  intro same
  have mem : ((0,0) : Int × Int)∈left.map (site a b) := by
    apply List.mem_map.mpr
    exact ⟨((0,0,0),(0,0,0)),List.Mem.head _,by simp [site,quadratic]⟩
  have hit := same.mem_iff.mp mem
  have aa := Int.mul_pos_of_neg_of_neg ha ha
  have ab := Int.mul_neg_of_neg_of_pos ha hb
  have bb := Int.mul_pos hb hb
  simp [right,site,quadratic,Prod.mk.injEq] at hit
  omega

theorem lengths (a b : Int) :
    (left.map (site a b)).length=5 ∧ (right.map (site a b)).length=5 := by
  simp only [List.length_map]
  exact ⟨rfl,rfl⟩

end Erdos41.DigitFivePointSwitch
#print axioms Erdos41.DigitFivePointSwitch.evaluation
#print axioms Erdos41.DigitFivePointSwitch.coefficient_tables
#print axioms Erdos41.DigitFivePointSwitch.four_views
#print axioms Erdos41.DigitFivePointSwitch.different
#print axioms Erdos41.DigitFivePointSwitch.lengths

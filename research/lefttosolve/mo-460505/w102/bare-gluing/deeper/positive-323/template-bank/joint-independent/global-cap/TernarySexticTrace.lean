import TernarySignedDegree

namespace W102.TernarySexticTrace
open W102.TernarySignedDegree

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def verticalModel {ι : Type} (a b : V ι → T) (p : List (Term ι))
    (u : T) (x : V ι) : T := (a x+u*b x)+(u*u)*value p x

def verticalSum {ι : Type} (f : T → V ι → T) (x : V ι) : T :=
  (f 0 x+f 1 x)+f 2 x

private theorem ternarySum (a b c : T) :
    (((a+0*b)+(0*0)*c)+((a+1*b)+(1*1)*c))+((a+2*b)+(2*2)*c)=2*c := by grind

private theorem symmetricTwice (u v c q : T) (h : u+v=(c+q)+(c+q)) :
    2*u+2*v=c+q := by grind

theorem vertical_sum {ι : Type} (a b : V ι → T) (p : List (Term ι)) (x : V ι) :
    verticalSum (verticalModel a b p) x=2*value p x := ternarySum _ _ _

/-- Arbitrary coefficients of vertical powers zero and one disappear. A cubic
coefficient of the vertical square leaves only a constant and a quadratic form. -/
theorem symmetric_vertical_trace {ι : Type} (a b : V ι → T) (p : List (Term ι)) (x : V ι) :
    verticalSum (verticalModel a b p) x+verticalSum (verticalModel a b p) (neg x)
      = constantPart p+quadraticPart p x := by
  rw [vertical_sum, vertical_sum]
  exact symmetricTwice _ _ _ _ (symmetric_value p x)

def tally {ρ : Type} (w : List ρ) (f : ρ → T) : T :=
  match w with
  | [] => 0
  | z::zs => f z+tally zs f

private theorem tallyZero {ρ : Type} (w : List ρ) : tally w (fun _ => 0)=0 := by
  induction w with
  | nil => rfl
  | cons z zs ih => change 0+tally zs (fun _ => 0)=0; rw [ih] <;> rfl

private theorem shuffle (a b c d : T) : (a+b)+(c+d)=(a+c)+(b+d) := by grind

theorem tally_add {ρ : Type} (w : List ρ) (f g : ρ → T) :
    tally w (fun z => f z+g z)=tally w f+tally w g := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
    change (f z+g z)+tally zs (fun y => f y+g y)=(f z+tally zs f)+(g z+tally zs g)
    rw [ih]
    exact shuffle _ _ _ _

theorem tally_scale {ρ : Type} (w : List ρ) (s : T) (f : ρ → T) :
    tally w (fun z => s*f z)=s*tally w f := by
  induction w with
  | nil => change 0=s*0; grind
  | cons z zs ih =>
    change s*f z+tally zs (fun y => s*f y)=s*(f z+tally zs f)
    rw [ih]
    grind

theorem tally_congr {ρ : Type} (w : List ρ) {f g : ρ → T}
    (agree : ∀ r, f r=g r) : tally w f=tally w g := by
  exact congrArg (tally w) (funext agree)

private theorem tallyTerm {ρ ι : Type} (w : List ρ) (x : ρ → V ι)
    (ann : ∀ i j, tally w (fun r => x r i*x r j)=0) (m : Term ι) :
    tally w (fun r => quadraticTerm m (x r))=0 := by
  cases m with
  | constant a => exact tallyZero w
  | linear a i => exact tallyZero w
  | cubic a i j k => exact tallyZero w
  | quadratic a i j =>
    change tally w (fun r => (a*x r i)*x r j)=0
    calc
      _ = tally w (fun r => a*(x r i*x r j)) := tally_congr w (fun _ => Fin.mul_assoc _ _ _)
      _ = a*tally w (fun r => x r i*x r j) := tally_scale w a _
      _ = 0 := by rw [ann]; grind

theorem tally_quadratic {ρ ι : Type} (w : List ρ) (x : ρ → V ι)
    (ann : ∀ i j, tally w (fun r => x r i*x r j)=0) (p : List (Term ι)) :
    tally w (fun r => quadraticPart p (x r))=0 := by
  induction p with
  | nil => exact tallyZero w
  | cons m ms ih =>
    change tally w (fun r => quadraticTerm m (x r)+quadraticPart ms (x r))=0
    rw [tally_add, tallyTerm w x ann m, ih] <;> rfl

theorem tally_quadratic_trace {ρ ι : Type} (w : List ρ) (x : ρ → V ι)
    (mass : tally w (fun _ => 1)=0)
    (ann : ∀ i j, tally w (fun r => x r i*x r j)=0) (c : T) (p : List (Term ι)) :
    tally w (fun r => c+quadraticPart p (x r))=0 := by
  have constZero : tally w (fun _ => c)=0 := by
    calc
      _ = tally w (fun _ => c*1) := tally_congr w (fun _ => by grind)
      _ = c*tally w (fun _ => 1) := tally_scale w c _
      _ = 0 := by rw [mass]; grind
  rw [tally_add, constZero, tally_quadratic w x ann p] <;> rfl

end W102.TernarySexticTrace

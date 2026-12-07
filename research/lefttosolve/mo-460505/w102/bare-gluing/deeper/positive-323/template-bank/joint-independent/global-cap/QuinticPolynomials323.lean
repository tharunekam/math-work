import BareSexticProjection323

namespace W102.Sextic323.QuinticPolynomials
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323

/-- A monomial in one vertical variable and arbitrarily repeated horizontal variables. -/
structure Monomial (ι : Type) where
  coefficient : T
  verticalExponent : Nat
  horizontalIndices : List ι

def horizontal {ι : Type} (a : T) : List ι → V ι → T
  | [], _ => a
  | i::is, x => horizontal (a*x i) is x

def power (u : T) : Nat → T
  | 0 => 1
  | n+1 => power u n*u

def evalMonomial {ι : Type} (m : Monomial ι) (u : T) (x : V ι) : T :=
  power u m.verticalExponent * horizontal m.coefficient m.horizontalIndices x

def evalPolynomial {ι : Type} : List (Monomial ι) → T → V ι → T
  | [], _, _ => 0
  | m::ms, u, x => evalMonomial m u x+evalPolynomial ms u x

def Quintic {ι : Type} (p : List (Monomial ι)) : Prop :=
  ∀ m ∈ p, m.verticalExponent+m.horizontalIndices.length≤5

private theorem horizontal_term {ι : Type} (a : T) (is : List ι) (h : is.length≤3) :
    ∃ t : Term ι, ∀ x : V ι, horizontal a is x=termValue t x := by
  cases is with
  | nil => exact ⟨.constant a,fun _ => rfl⟩
  | cons i is =>
    cases is with
    | nil => exact ⟨.linear a i,fun _ => rfl⟩
    | cons j is =>
      cases is with
      | nil => exact ⟨.quadratic a i j,fun _ => rfl⟩
      | cons k is =>
        cases is with
        | nil => exact ⟨.cubic a i j k,fun _ => rfl⟩
        | cons l ls => simp at h

private theorem exp0 : ∀ u c : T, power u 0*c=(c+u*0)+(u*u)*0 := by decide
private theorem exp1 : ∀ u c : T, power u 1*c=(0+u*c)+(u*u)*0 := by decide
private theorem exp2 : ∀ u c : T, power u 2*c=(0+u*0)+(u*u)*(c+0) := by decide
private theorem exp3 : ∀ u c : T, power u 3*c=(0+u*c)+(u*u)*0 := by decide
private theorem exp4 : ∀ u c : T, power u 4*c=(0+u*0)+(u*u)*(c+0) := by decide
private theorem exp5 : ∀ u c : T, power u 5*c=(0+u*c)+(u*u)*0 := by decide

private theorem one_monomial {ι : Type} (m : Monomial ι)
    (hm : m.verticalExponent+m.horizontalIndices.length≤5) :
    ∃ a b : V ι → T, ∃ p : List (Term ι), ∀ u x,
      evalMonomial m u x=verticalModel a b p u x := by
  rcases m with ⟨c,e,is⟩
  change e+is.length≤5 at hm
  have he : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨horizontal c is,fun _ => 0,[],fun u x => exp0 u (horizontal c is x)⟩
  · exact ⟨fun _ => 0,horizontal c is,[],fun u x => exp1 u (horizontal c is x)⟩
  · obtain ⟨t,ht⟩ := horizontal_term c is (by omega)
    refine ⟨fun _ => 0,fun _ => 0,[t],?_⟩
    intro u x
    change power u 2*horizontal c is x=(0+u*0)+(u*u)*(termValue t x+0)
    rw [← ht x]
    exact exp2 u _
  · exact ⟨fun _ => 0,horizontal c is,[],fun u x => exp3 u (horizontal c is x)⟩
  · obtain ⟨t,ht⟩ := horizontal_term c is (by omega)
    refine ⟨fun _ => 0,fun _ => 0,[t],?_⟩
    intro u x
    change power u 4*horizontal c is x=(0+u*0)+(u*u)*(termValue t x+0)
    rw [← ht x]
    exact exp4 u _
  · exact ⟨fun _ => 0,horizontal c is,[],fun u x => exp5 u (horizontal c is x)⟩

private theorem append_value {ι : Type} (p q : List (Term ι)) (x : V ι) :
    value (p++q) x=value p x+value q x := by
  induction p with
  | nil => change value q x=0+value q x; grind
  | cons h p ih =>
    change termValue h x+value (p++q) x=(termValue h x+value p x)+value q x
    rw [ih]
    grind

private theorem combine (a b c d e f u : T) :
    ((a+u*b)+(u*u)*c)+((d+u*e)+(u*u)*f)=((a+d)+u*(b+e))+(u*u)*(c+f) := by grind

/-- Ordinary total degree at most five gives arbitrary vertical coefficients in degrees
zero and one, and a horizontal polynomial of degree at most three in degree two. -/
theorem quintic_has_vertical_model {ι : Type} (terms : List (Monomial ι)) (bound : Quintic terms) :
    ∃ a b : V ι → T, ∃ p : List (Term ι), evalPolynomial terms=verticalModel a b p := by
  induction terms with
  | nil =>
    refine ⟨fun _ => 0,fun _ => 0,[],?_⟩
    funext u x
    change (0:T)=(0+u*0)+(u*u)*0
    grind
  | cons m ms ih =>
    obtain ⟨a,b,p,h⟩ := one_monomial m (bound m (by simp))
    obtain ⟨d,e,q,k⟩ := ih (fun t ht => bound t (List.mem_cons_of_mem m ht))
    refine ⟨fun x => a x+d x,fun x => b x+e x,p++q,?_⟩
    funext u x
    change evalMonomial m u x+evalPolynomial ms u x=_
    rw [h u x,k]
    simp only [verticalModel,append_value]
    exact combine _ _ _ _ _ _ _

/-- A scalar linear functional whose values match an unrestricted ordinary quintic on
the protected signed fibres of specimen 323 vanishes on every ternary vector. -/
theorem no_nonzero_degree_five_component (L : Point → T) (lin : Additive L)
    (terms : List (Monomial H)) (bound : Quintic terms)
    (observed : SignedObservations L (evalPolynomial terms)) : ∀ q, L q=0 := by
  obtain ⟨a,b,p,h⟩ := quintic_has_vertical_model terms bound
  rw [h] at observed
  exact no_nonzero_quintic_signed_component L lin a b p observed

end W102.Sextic323.QuinticPolynomials

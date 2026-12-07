import Init

namespace W102.TernarySignedDegree

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev T := Fin 3
abbrev V (ι : Type) := ι → T

def plus {ι : Type} (x y : V ι) : V ι := fun i => x i + y i
def neg {ι : Type} (x : V ι) : V ι := fun i => 2 * x i
def minus {ι : Type} (x y : V ι) : V ι := fun i => x i + 2 * y i

/-- Monomials of arbitrary ternary scalar polynomials of total degree at most three. -/
inductive Term (ι : Type) where
  | constant (a : T)
  | linear (a : T) (i : ι)
  | quadratic (a : T) (i j : ι)
  | cubic (a : T) (i j k : ι)

def termValue {ι : Type} : Term ι → V ι → T
  | .constant a, _ => a
  | .linear a i, x => a * x i
  | .quadratic a i j, x => a * x i * x j
  | .cubic a i j k, x => a * x i * x j * x k

def constantTerm {ι : Type} : Term ι → T
  | .constant a => a
  | _ => 0

def quadraticTerm {ι : Type} : Term ι → V ι → T
  | .quadratic a i j, x => a * x i * x j
  | _, _ => 0

def value {ι : Type} : List (Term ι) → V ι → T
  | [], _ => 0
  | m :: ms, x => termValue m x + value ms x

def constantPart {ι : Type} : List (Term ι) → T
  | [] => 0
  | m :: ms => constantTerm m + constantPart ms

def quadraticPart {ι : Type} : List (Term ι) → V ι → T
  | [], _ => 0
  | m :: ms, x => quadraticTerm m x + quadraticPart ms x

def sym {ι : Type} (f : V ι → T) (x : V ι) : T := f x + f (neg x)

def symFiber {ι : Type} (f : V ι → T) (x e : V ι) : T :=
  (sym f x + sym f (plus x e)) + sym f (minus x e)

local instance : Std.Associative (α:=T) (·+·) := ⟨by decide⟩
local instance : Std.Commutative (α:=T) (·+·) := ⟨by decide⟩

private theorem shuffle : ∀ a b c d : T, (a+b)+(c+d)=(a+c)+(b+d) := by intros; ac_rfl
private theorem shuffleThree : ∀ a b c d e f : T,
    ((a+b)+(c+d))+(e+f)=((a+c)+e)+((b+d)+f) := by intros; ac_rfl
private theorem linCancel : ∀ c u : T, c*u+c*(2*u)=0 := by decide
private theorem cubicCancel : ∀ c u v w : T,
    c*u*v*w+c*(2*u)*(2*v)*(2*w)=0 := by intros; grind
private theorem quadSym : ∀ c a b : T, c*a*b+c*(2*a)*(2*b)=(0+c*a*b)+(0+c*a*b) := by decide
private theorem quadFiber : ∀ c a b u v : T,
    ((c*a*b+c*(2*a)*(2*b))+
       (c*(a+u)*(b+v)+c*(2*(a+u))*(2*(b+v))))+
       (c*(a+2*u)*(b+2*v)+c*(2*(a+2*u))*(2*(b+2*v)))=c*u*v := by intros; grind
private theorem constFiber : ∀ a : T, ((a+a)+(a+a))+(a+a)=0 := by decide
private theorem constSym : ∀ a : T, a+a=(a+0)+(a+0) := by decide
private theorem zeroRight : ∀ a : T, a+0=a := by decide
private theorem doubleInjective : ∀ a b : T, a+a=b+b → a=b := by decide

private theorem symAdd {ι : Type} (f g : V ι → T) (x : V ι) :
    sym (fun z => f z+g z) x=sym f x+sym g x := shuffle _ _ _ _

private theorem fiberAdd {ι : Type} (f g : V ι → T) (x e : V ι) :
    symFiber (fun z => f z+g z) x e=symFiber f x e+symFiber g x e := by
  simp only [symFiber, symAdd]
  exact shuffleThree _ _ _ _ _ _

private theorem monomialFiber {ι : Type} (m : Term ι) (x e : V ι) :
    symFiber (termValue m) x e=quadraticTerm m e := by
  cases m with
  | constant a => exact constFiber a
  | linear a i =>
    simp only [symFiber, sym, termValue, neg, plus, minus, quadraticTerm, linCancel] <;> rfl
  | quadratic a i j => exact quadFiber a (x i) (x j) (e i) (e j)
  | cubic a i j k =>
    simp only [symFiber, sym, termValue, neg, plus, minus, quadraticTerm, cubicCancel] <;> rfl

private theorem monomialSym {ι : Type} (m : Term ι) (x : V ι) :
    sym (termValue m) x=(constantTerm m+quadraticTerm m x)+(constantTerm m+quadraticTerm m x) := by
  cases m with
  | constant a => exact constSym a
  | linear a i => exact linCancel a (x i)
  | quadratic a i j => exact quadSym a (x i) (x j)
  | cubic a i j k => exact cubicCancel a (x i) (x j) (x k)

/-- The sum over a parallel three-point fibre and its negative depends only on
the fibre direction and only on the degree-two part of the cubic polynomial. -/
theorem symmetric_fiber_sum {ι : Type} (p : List (Term ι)) (x e : V ι) :
    symFiber (value p) x e=quadraticPart p e := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change symFiber (fun z => termValue m z+value ms z) x e=quadraticTerm m e+quadraticPart ms e
    rw [fiberAdd, monomialFiber, ih]

theorem parallel_fibers {ι : Type} (p : List (Term ι)) (x y e : V ι) :
    symFiber (value p) x e=symFiber (value p) y e :=
  (symmetric_fiber_sum p x e).trans (symmetric_fiber_sum p y e).symm

/-- The equality also holds when the predictor was specified only at a point and its negative. -/
theorem symmetric_value {ι : Type} (p : List (Term ι)) (x : V ι) :
    sym (value p) x=(constantPart p+quadraticPart p x)+(constantPart p+quadraticPart p x) := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change sym (fun z => termValue m z+value ms z) x=
      ((constantTerm m+constantPart ms)+(quadraticTerm m x+quadraticPart ms x))+
      ((constantTerm m+constantPart ms)+(quadraticTerm m x+quadraticPart ms x))
    rw [symAdd, monomialSym, ih]
    rw [shuffle (constantTerm m) (constantPart ms) (quadraticTerm m x) (quadraticPart ms x)]
    exact shuffle _ _ _ _

structure SameOrbitValues {ι : Type} (p : List (Term ι)) (d t : V ι) (a : T) : Prop where
  atBase : value p d=a
  atNegativeBase : value p (neg d)=a
  atPlus : value p (plus d t)=a
  atNegativePlus : value p (neg (plus d t))=a
  atMinus : value p (minus d t)=a
  atNegativeMinus : value p (neg (minus d t))=a

/-- Six equal signed-orbit values force every even hole value to equal the same constant. -/
theorem signed_hole_eq_constant {ι : Type} (p : List (Term ι)) (d t : V ι) (a : T)
    (orb : SameOrbitValues p d t a) (evenHole : value p (neg t)=value p t) :
    value p t=constantPart p := by
  have zero : quadraticPart p t=0 := by
    rw [← symmetric_fiber_sum p d t]
    simp only [symFiber, sym, orb.atBase, orb.atNegativeBase, orb.atPlus, orb.atNegativePlus,
      orb.atMinus, orb.atNegativeMinus]
    exact constFiber a
  have hs := symmetric_value p t
  unfold sym at hs
  rw [evenHole, zero, zeroRight] at hs
  exact doubleInjective _ _ hs

theorem incompatible_signed_holes {ι : Type} (p : List (Term ι)) (d₁ t₁ d₂ t₂ : V ι) (a b : T)
    (first : SameOrbitValues p d₁ t₁ a) (second : SameOrbitValues p d₂ t₂ b)
    (even₁ : value p (neg t₁)=value p t₁) (even₂ : value p (neg t₂)=value p t₂)
    (apart : value p t₁≠value p t₂) : False :=
  apart ((signed_hole_eq_constant p d₁ t₁ a first even₁).trans
    (signed_hole_eq_constant p d₂ t₂ b second even₂).symm)

end W102.TernarySignedDegree

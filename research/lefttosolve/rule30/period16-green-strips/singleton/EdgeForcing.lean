import DyadicAnd

namespace Rule30DyadicEdges
open Rule30DyadicAnd (Orbit lin)

def ForcedLaw (x source : Orbit) := ∀t i, x (t+1) i =
  (lin (x t (i-1)) (x t i) (x t (i+1)) ^^ source t i)

def response (s : Orbit) : Nat → Nat → Int → Bool
  | 0,t,i => s t i
  | k+1,t,i =>
    let n : Nat := 2^k
    response s k (t+n) i ^^ (response s k t (i-(n:Int)) ^^
      (response s k t i ^^ response s k t (i+(n:Int))))

private theorem compose (a b c d e h l m r : Bool) :
    (lin (lin a b c ^^ l) (lin b c d ^^ m) (lin c d e ^^ r) ^^ h) =
      (lin a c e ^^ (h ^^ (l ^^ (m ^^ r)))) := by
  revert a b c d e h l m r
  decide +kernel

/-- The nonlinear correction to the three-site Rule 150 contribution
over an arbitrary dyadic time step, at every physical site. -/
theorem cone (x source : Orbit) (law : ForcedLaw x source) (k t : Nat) (i : Int) :
    x (t+2^k) i =
      (lin (x t (i-((2^k:Nat):Int))) (x t i) (x t (i+((2^k:Nat):Int))) ^^
        response source k t i) := by
  induction k generalizing t i with
  | zero => simpa [response] using law t i
  | succ k ih =>
    let n : Nat:=2^k
    have power : 2^(k+1)=n+n := by dsimp [n]; rw [Nat.pow_succ,Nat.mul_two]
    have outer:=ih (t+n) i
    have left:=ih t (i-(n:Int))
    have center:=ih t i
    have right:=ih t (i+(n:Int))
    change x (t+n+n) i = _ at outer
    change x (t+n) (i-(n:Int)) = _ at left
    change x (t+n) i = _ at center
    change x (t+n) (i+(n:Int)) = _ at right
    rw [power,show t+(n+n)=t+n+n by omega,outer]
    change (lin (x (t+n) (i-(n:Int))) (x (t+n) i) (x (t+n) (i+(n:Int))) ^^
      response source k (t+n) i) = _
    rw [left,center,right]
    change (lin
      (lin (x t (i-(n:Int)-(n:Int))) (x t (i-(n:Int))) (x t (i-(n:Int)+(n:Int))) ^^
        response source k t (i-(n:Int)))
      (lin (x t (i-(n:Int))) (x t i) (x t (i+(n:Int))) ^^ response source k t i)
      (lin (x t (i+(n:Int)-(n:Int))) (x t (i+(n:Int))) (x t (i+(n:Int)+(n:Int))) ^^
        response source k t (i+(n:Int))) ^^ response source k (t+n) i) = _
    rw [show i-(n:Int)-(n:Int)=i-((n+n:Nat):Int) by omega,
      show i+(n:Int)+(n:Int)=i+((n+n:Nat):Int) by omega,
      show i-(n:Int)+(n:Int)=i by omega,show i+(n:Int)-(n:Int)=i by omega]
    exact compose _ _ _ _ _ _ _ _ _


private theorem truth (a b : Bool) (h : (a=true ↔ b=true)) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem xor_truth (a b : Bool) :
    (a ^^ b)=true ↔ ¬(a=true ↔ b=true) := by
  cases a <;> cases b <;> decide

def leftFrame (t : Nat) (i : Int) := decide
  ((t=0 ∧ 0≤i ∧ i%3=0) ∨ (0<t ∧ -(t:Int)≤i))

def leftSource (t : Nat) (i : Int) := decide (0<t ∧ i= -(t:Int))

def rightFrame (t : Nat) (i : Int) := decide
  ((i<(t:Int) ∧ i%2=0) ∨ i=(t:Int))

def rightSource (t : Nat) (i : Int) := decide (i=(t:Int)-1 ∧ t%2=1)

theorem left_forcing : ForcedLaw leftFrame leftSource := by
  intro t i
  apply truth
  simp only [leftFrame,leftSource,lin,xor_truth,decide_eq_true_eq]
  omega

theorem right_forcing : ForcedLaw rightFrame rightSource := by
  intro t i
  apply truth
  simp only [rightFrame,rightSource,lin,xor_truth,decide_eq_true_eq]
  omega

private theorem dyadic_mod_three (k : Nat) : 2^k%3≠0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem dyadic_even (k : Nat) : 2^(k+1)%2=0 := by
  rw [Nat.pow_succ]; omega

private theorem true_of {p : Prop} [Decidable p] (h : p) : decide p=true := by simp [h]
private theorem false_of {p : Prop} [Decidable p] (h : ¬p) : decide p=false := by simp [h]

private theorem left_corners (n t : Nat) (h : t<n) (mod3 : n%3≠0) :
    leftFrame (t+n) 0=true ∧ leftFrame t (0-(n:Int))=false ∧
    leftFrame t 0=true ∧ leftFrame t (0+(n:Int))=decide (0<t) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply true_of
    right
    constructor <;> omega
  · apply false_of
    intro e
    omega
  · apply true_of
    by_cases z : t=0
    · left; exact ⟨z,by decide,by decide⟩
    · right; constructor <;> omega
  · apply truth
    simp only [leftFrame,Int.zero_add,decide_eq_true_eq]
    omega

private theorem right_corners (n t : Nat) (h : t<n) (even : n%2=0) :
    rightFrame (t+n) 0=true ∧ rightFrame t (0-(n:Int))=true ∧
    rightFrame t 0=true ∧ rightFrame t (0+(n:Int))=false := by
  have negativeEven : (0-(n:Int))%2=0 := by
    have en : 0-(n:Int)= -2*((n/2:Nat):Int) := by omega
    rw [en]; omega
  refine ⟨?_,?_,?_,?_⟩
  · apply true_of
    left; exact ⟨by omega,by decide⟩
  · apply true_of
    left; exact ⟨by omega,negativeEven⟩
  · apply true_of
    by_cases z : t=0
    · right; omega
    · left; exact ⟨by omega,by decide⟩
  · apply false_of
    intro e
    omega

/-- The two artificial half-plane backgrounds give the actual light-cone edge responses. -/
theorem left_response (k t : Nat) (h : t<2^k) :
    response leftSource k t 0=decide (0<t) := by
  have c:=cone leftFrame leftSource left_forcing k t 0
  obtain ⟨last,l,mid,r⟩:=left_corners (2^k) t h (dyadic_mod_three k)
  rw [last,l,mid,r] at c
  cases d : decide (0<t) <;> cases a : response leftSource k t 0 <;> simp_all [lin]

theorem right_response (k t : Nat) (h : t<2^(k+1)) :
    response rightSource (k+1) t 0=true := by
  have c:=cone rightFrame rightSource right_forcing (k+1) t 0
  obtain ⟨last,l,mid,r⟩:=right_corners (2^(k+1)) t h (dyadic_even k)
  rw [last,l,mid,r] at c
  simpa [lin] using c.symm

end Rule30DyadicEdges
#print axioms Rule30DyadicEdges.cone
#print axioms Rule30DyadicEdges.left_forcing
#print axioms Rule30DyadicEdges.right_forcing
#print axioms Rule30DyadicEdges.left_response
#print axioms Rule30DyadicEdges.right_response

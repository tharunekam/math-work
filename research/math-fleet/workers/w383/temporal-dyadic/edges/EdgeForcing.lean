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

/-- The left-edge source in the genuine light cone is active only at positive times. -/
theorem left_response (k t : Nat) (h : t<2^k) :
    response leftSource k t 0=decide (0<t) := by
  have c:=cone leftFrame leftSource left_forcing k t 0
  have m:=dyadic_mod_three k
  have left : leftFrame t (0-((2^k:Nat):Int))=false := by
    simp [leftFrame] <;> omega
  have center : leftFrame t 0=true := by simp [leftFrame] <;> omega
  have right : leftFrame t (0+((2^k:Nat):Int))=decide (0<t) := by
    apply truth
    simp only [leftFrame,Int.zero_add,decide_eq_true_eq]
    omega
  have last : leftFrame (t+2^k) 0=true := by simp [leftFrame] <;> omega
  rw [left,center,right,last] at c
  cases d : decide (0<t) <;> cases v : response leftSource k t 0 <;> simp_all [lin]

/-- The right adjacent pair is black at exactly the odd cone ages. -/
theorem right_response (k t : Nat) (h : t<2^(k+1)) :
    response rightSource (k+1) t 0=true := by
  have c:=cone rightFrame rightSource right_forcing (k+1) t 0
  have negEven : (0-((2^(k+1):Nat):Int))%2=0 := by
    have eq : 0-((2^(k+1):Nat):Int) = -((2^k:Nat):Int)-((2^k:Nat):Int) := by
      rw [Nat.pow_succ]; omega
    rw [eq]; omega
  have left : rightFrame t (0-((2^(k+1):Nat):Int))=true := by
    apply truth
    simp only [rightFrame,decide_eq_true_eq]
    omega
  have center : rightFrame t 0=true := by simp [rightFrame] <;> omega
  have right : rightFrame t (0+((2^(k+1):Nat):Int))=false := by
    simp [rightFrame] <;> omega
  have last : rightFrame (t+2^(k+1)) 0=true := by simp [rightFrame] <;> omega
  rw [left,center,right,last] at c
  simpa [lin] using c.symm

end Rule30DyadicEdges
#print axioms Rule30DyadicEdges.cone
#print axioms Rule30DyadicEdges.left_forcing
#print axioms Rule30DyadicEdges.right_forcing
#print axioms Rule30DyadicEdges.left_response
#print axioms Rule30DyadicEdges.right_response

prelude
import PhysicalANF
import DrivenPascal

namespace Rule30PhysicalMask

open Rule30Control (Support Input Observation readANF prepend)
open Rule30Character (Row flip diff)
open Rule30Driven (supportDerivative)
local infixl:65 " ⊻ " => Bool.xor

def write (a : Row) (j : Nat) (b : Bool) : Row := fun i => if i=j then b else a i

/-- The descending input variables replace exactly the physical sites below w. -/
def graft (w : Nat) (a : Row) (x : Input) : Row :=
  fun i => if i<w then x (w-(i+1)) else a i

theorem graft_succ (w : Nat) (a : Row) (b : Bool) (x : Input) :
    graft (w+1) a (prepend b x) = graft w (write a w b) x := by
  funext i
  by_cases h : i<w
  · have h' : i<w+1 := by omega
    have eq : w+1-(i+1) = (w-(i+1))+1 := by omega
    simp only [graft,if_pos h,if_pos h',eq]
    rfl
  · by_cases hi : i=w
    · subst i
      simp [graft,write,prepend]
    · have h' : ¬i<w+1 := by omega
      simp [graft,h,h',write,hi]

theorem graft_flip (w : Nat) (a : Row) (x : Input) :
    flip w (graft w (write a w false) x) = graft w (write a w true) x := by
  funext i
  by_cases h : i=w
  · subst i
    simp [Rule30Character.flip,graft,write]
  · simp [Rule30Character.flip,graft,write,h]

def physicalD : Support → (Row → Bool) → Row → Bool
  | [], f => f
  | false::s,f => physicalD s f
  | true::s,f => physicalD s (diff s.length f)

private theorem zero_cons : prepend false (fun _ => false) = (fun _ => false) := by
  funext i
  cases i <;> rfl

theorem measured_partial : ∀ (s : Support) (f : Row → Bool) (a : Row),
    readANF s (fun x => f (graft s.length a x)) =
      physicalD s f (graft s.length a (fun _ => false))
  | [],_,_ => rfl
  | false::s,f,a => by
    change readANF s (fun x => f (graft (s.length+1) a (prepend false x))) = _
    simp only [graft_succ]
    rw [measured_partial]
    change physicalD s f (graft s.length (write a s.length false) _) = physicalD s f (graft (s.length+1) a _)
    rw [←graft_succ,zero_cons]
  | true::s,f,a => by
    change readANF s (fun x => f (graft (s.length+1) a (prepend false x)) ⊻ f (graft (s.length+1) a (prepend true x))) = _
    simp only [graft_succ,←graft_flip]
    change readANF s (fun x => diff s.length f (graft s.length (write a s.length false) x)) = _
    rw [measured_partial]
    change physicalD s (diff s.length f) (graft s.length (write a s.length false) _) =
      physicalD s (diff s.length f) (graft (s.length+1) a _)
    rw [←graft_succ,zero_cons]

/-- Every forbidden mask has a top alternating string followed by the
first consecutive pair of included variables. -/
def forbidden : Nat → Support → Support
  | 0,s => true::true::s
  | k+1,s => true::false::forbidden k s

theorem forbidden_length (k : Nat) (s : Support) :
    (forbidden k s).length=s.length+2*(k+1) := by
  induction k with
  | zero => simp [forbidden]
  | succ k ih => simp only [forbidden,List.length_cons,ih]; omega

theorem classify_illegal : ∀ s : Support, ¬Rule30Control.legal s →
    ∃ k t, s=forbidden k t
  | [],h => False.elim (h True.intro)
  | false::_,h => False.elim (h True.intro)
  | [true],h => False.elim (h True.intro)
  | true::true::s,_ => ⟨0,s,rfl⟩
  | true::false::s,h => by
    obtain ⟨k,t,ht⟩ := classify_illegal s h
    exact ⟨k+1,t,congrArg (fun a : Support => true::false::a) ht⟩

theorem forbidden_partial (k : Nat) (s : Support) (f : Row → Bool) :
    physicalD (forbidden k s) f = physicalD s (supportDerivative s.length (k+1) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change physicalD (forbidden k s) (diff ((forbidden k s).length+1) f) = _
    rw [ih,forbidden_length]
    rfl

theorem constant_false : ∀ s : Support, physicalD s (fun _ => false) = fun _ => false
  | [] => rfl
  | false::s => constant_false s
  | true::s => constant_false s

#print axioms measured_partial
#print axioms classify_illegal
#print axioms forbidden_partial

end Rule30PhysicalMask

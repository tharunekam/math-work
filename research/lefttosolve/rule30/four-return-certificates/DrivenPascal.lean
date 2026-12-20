prelude
import ControlCharacter
import PascalDerivative

namespace Rule30Driven

open Rule30Character

local infixl:65 " ⊻ " => Bool.xor

def supportDerivative (j : Nat) : Nat → Observable → Observable
  | 0, f => diff j f
  | k+1, f => supportDerivative j k (diff (j+2*k+1) f)

private theorem shuffle (a b c d : Bool) :
    (a ⊻ b) ⊻ (c ⊻ d) = (a ⊻ c) ⊻ (b ⊻ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem togglePair (a b : Bool) : (!a) ⊻ (!b) = a ⊻ b := by
  cases a <;> cases b <;> rfl

private theorem discardConst (j : Nat) : ∀ (k : Nat) (t : Bool) (a : Row),
    supportDerivative j k (fun _ => t) a = false
  | 0,t,a => by change t ⊻ t = false; cases t <;> rfl
  | k+1,t,a => discardConst j k (t ⊻ t) a

private theorem linear (j : Nat) : ∀ (k : Nat) (f g : Observable) (a : Row),
    supportDerivative j k (fun x => f x ⊻ g x) a =
      supportDerivative j k f a ⊻ supportDerivative j k g a
  | 0,_,_,_ => shuffle _ _ _ _
  | k+1,f,g,a => by
    have h : diff (j+2*k+1) (fun x => f x ⊻ g x) =
        (fun x => diff (j+2*k+1) f x ⊻ diff (j+2*k+1) g x) :=
      funext fun _ => shuffle _ _ _ _
    change supportDerivative j k (diff _ _) a = _
    rw [h]
    exact linear j k _ _ a

private theorem dropNot (j : Nat) (k : Nat) (f : Observable) (a : Row) :
    supportDerivative j k (fun x => !f x) a = supportDerivative j k f a := by
  cases k with
  | zero => exact togglePair _ _
  | succ k =>
    have h : diff (j+2*k+1) (fun x => !f x) = diff (j+2*k+1) f :=
      funext fun _ => togglePair _ _
    exact congrArg (fun v => supportDerivative j k v a) h

/-- Common arbitrary western controls do not alter any of the prescribed
alternating derivatives, even on the two lowest freely varied inputs. -/
theorem pascal_of_driven_strip (p q : Signal) (n : Nat) :
    ∀ (j k : Nat) (a : Row),
      supportDerivative j k (fun x => trajectory p q x n (j+2*k)) a =
        Rule30Pascal.pascal n k := by
  induction n with
  | zero =>
    intro j k a
    cases k with
    | zero =>
      change a j ⊻ Rule30Character.flip j a j = true
      simp only [Rule30Character.flip]
      cases a j <;> rfl
    | succ k =>
      let m := j+2*k
      have h : diff (m+1) (fun x : Row => x (m+2)) = (fun _ => false) := by
        funext x
        simp only [diff,Rule30Character.flip,if_neg (show m+2≠m+1 by omega)]
        cases x (m+2) <;> rfl
      rw [show j+2*(k+1)=m+2 by dsimp [m]; omega]
      change supportDerivative j k (diff (m+1) (fun x : Row => x (m+2))) a = false
      rw [h]
      exact discardConst j k false a
  | succ n ih =>
    intro j k a
    cases k with
    | zero =>
      change (trajectory p q a (n+1) j ⊻ trajectory p q (Rule30Character.flip j a) (n+1) j) = true
      rw [own_bit]
      cases trajectory p q a (n+1) j <;> rfl
    | succ k =>
      let m := j+2*k
      have hm : j+2*(k+1)=m+2 := by dsimp [m]; omega
      rw [hm]
      change supportDerivative j k (diff (m+1) (fun x => trajectory p q x (n+1) (m+2))) a = _
      rw [increment,linear,dropNot]
      have hi := ih j (k+1) a
      rw [hm] at hi
      change supportDerivative j k (diff (m+1) (fun x => trajectory p q x n (m+2))) a = _ at hi
      rw [hi,ih j k a]
      rfl

#print axioms pascal_of_driven_strip

end Rule30Driven

prelude
import PhaseHalving

namespace Rule30WrapPhase

def whiteParity (w:Nat→Bool) : Nat→Bool
  | 0=>false
  | t+1=>whiteParity w t ^^ !w t

private theorem adjacent_xor (a b c d:Bool) :
    ((a ^^ ((!c) || d)) ^^ (b ^^ (c || d)))=((a ^^ b) ^^ !d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_assoc' (a b c:Bool) : ((a ^^ b) ^^ c)=(a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- An even record causes the return discrepancy of the following odd
column to toggle at exactly the white times of the preceding odd column. -/
theorem after_even_tick (f e w:Nat→Bool) (p:Nat)
    (tick:∀t,f (t+1)=(f t ^^ (e t || w t)))
    (anti:∀t,e (t+p)= !e t) (old:∀t,w (t+p)=w t) (t:Nat) :
    (f ((t+1)+p) ^^ f (t+1))=((f (t+p) ^^ f t) ^^ !w t) := by
  rw [show (t+1)+p=(t+p)+1 by omega,tick (t+p),tick t,anti,old]
  exact adjacent_xor _ _ _ _

/-- The unknown return bit at phase zero is a single constant; all its
subsequent values have the parity of the preceding column's white count. -/
theorem after_even_prefix (f e w:Nat→Bool) (p:Nat)
    (tick:∀t,f (t+1)=(f t ^^ (e t || w t)))
    (anti:∀t,e (t+p)= !e t) (old:∀t,w (t+p)=w t) (t:Nat) :
    (f (t+p) ^^ f t)=((f p ^^ f 0) ^^ whiteParity w t) := by
  induction t with
  | zero=>cases a:f p <;> cases b:f 0 <;> simp [whiteParity,a]
  | succ t ih=>
    rw [after_even_tick f e w p tick anti old,ih,whiteParity,xor_assoc']

/-- An odd number of white observations in the old period makes the new
odd column anti-periodic at the doubled lag. -/
theorem next_odd_anti (f e w:Nat→Bool) (p:Nat)
    (tick:∀t,f (t+1)=(f t ^^ (e t || w t)))
    (anti:∀t,e (t+p)= !e t) (old:∀t,w (t+p)=w t)
    (odd:whiteParity w p=true) (t:Nat) : f (t+(p+p))= !f t := by
  let d:=fun t=>f (t+p) ^^ f t
  have ds:∀t,d (t+1)=(d t ^^ !w t):=fun t=>after_even_tick f e w p tick anti old t
  have h:=lag_constant d (fun t=> !w t) p ds (fun t=>by rw [old]) t
  have init:=after_even_prefix f e w p tick anti old p
  rw [odd] at init
  dsimp [d] at h
  rw [Nat.zero_add,init] at h
  rw [show t+(p+p)=(t+p)+p by omega]
  cases a:f ((t+p)+p) <;> cases b:f (t+p) <;> cases c:f t <;>
    cases u:f p <;> cases v:f 0 <;> simp [a,b,c,u,v] at h ⊢

end Rule30WrapPhase
#print axioms Rule30WrapPhase.after_even_tick
#print axioms Rule30WrapPhase.after_even_prefix
#print axioms Rule30WrapPhase.next_odd_anti

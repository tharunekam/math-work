prelude
import MeasuredNormalForm
import DyadicGate
import PhysicalMaskBridge

namespace Rule30PhysicalMask

open Rule30Control (Support Input Observation readANF legal pack Local law valueList)
open Rule30Character (Row Signal trajectory)
open Rule30Driven (supportDerivative)

/-- The algebraic normal form of each physical output coordinate contains
only the legal masks after any multiple of the indicated power of two. -/
theorem forbidden_coefficient_zero (r m : Nat) (p q : Signal) (a : Row) (s : Support)
    (hi : ¬legal s) (hw : s.length < 2 * 2^r) :
    readANF s (fun x => trajectory p q (graft s.length a x) (2^r*m) s.length)=false := by
  obtain ⟨k,t,rfl⟩ := classify_illegal s hi
  let f : Row → Bool := fun x => trajectory p q x (2^r*m) (forbidden k t).length
  change readANF (forbidden k t) (fun x => f (graft _ a x))=false
  rw [measured_partial,forbidden_partial]
  have hh := forbidden_length k t
  have small : k+1<2^r := by omega
  have hz : supportDerivative t.length (k+1) f = (fun _ => false) := by
    funext x
    dsimp only [f]
    rw [hh]
    exact Rule30DyadicGate.driven_dyadic_gate r m t.length (k+1) (by omega) small p q x
  rw [hz,constant_false]

private theorem agree_pack : ∀ (w : Nat) (x y : Input), pack w x=pack w y →
    ∀ i, i<w → x i=y i
  | 0,_,_,_,i,h => by omega
  | _+1,_,_,h,0,_ => congrArg Prod.snd h
  | w+1,x,y,h,i+1,hi => agree_pack w (Rule30Control.tail x) (Rule30Control.tail y)
      (congrArg Prod.fst h) i (by omega)

theorem graft_local (w : Nat) (a : Row) (f : Row → Bool) :
    Local w (fun x => f (graft w a x)) := by
  intro x y h
  apply congrArg f
  funext i
  by_cases hi : i<w
  · simp only [graft,if_pos hi]
    exact agree_pack w x y h _ (by omega)
  · simp [graft,hi]

theorem physical_legal_polynomial (w r m : Nat) (hw : w < 2 * 2^r)
    (p q : Signal) (a : Row) :
    ∃ ms : List Support, law w ms ∧
      valueList ms = (fun x => trajectory p q (graft w a x) (2^r*m) w) := by
  apply Rule30Control.legal_expansion
  · exact graft_local w a (fun x => trajectory p q x (2^r*m) w)
  · intro s hl hv
    classical
    by_cases good : legal s
    · exact good
    · have hz := forbidden_coefficient_zero r m p q a s good (hl ▸ hw)
      rw [hl] at hz
      rw [hz] at hv
      contradiction

#print axioms forbidden_coefficient_zero
#print axioms graft_local
#print axioms physical_legal_polynomial

end Rule30PhysicalMask

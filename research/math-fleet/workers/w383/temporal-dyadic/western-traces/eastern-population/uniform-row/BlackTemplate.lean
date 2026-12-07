prelude
import SeedBlack22

namespace Rule30BlackGap

/-- The first k black observations of a fixed site are equivalent to a
western alternating block of k bits, starting with the black site itself.
This finite form of Condrey's checkerboard fiber is independent of the
unobserved eastern half-line. -/
theorem black_iff_checker (x:Nat→Int→Bool) (u:correct x) (a k:Nat) :
    (∀t:Nat,t<k→x (a+t) 0=true) ↔
      (∀i:Nat,i<k→x a (-(i:Int))=decide (i%2=0)) := by
  constructor
  · intro all_ i hi
    simpa using (forced x u a k all_ i 0 (by omega)).1
  · intro initial
    have step (t i:Nat) (hi:t+i<k) : x (a+t) (-(i:Int))=decide (i%2=0) := by
      induction t generalizing i with
      | zero => simpa using initial i (by omega)
      | succ t ih =>
        rw [show a+(t+1)=a+t+1 by omega,u,
          show -(i:Int)-1= -((i+1:Nat):Int) by omega,ih (i+1) (by omega),ih i (by omega)]
        by_cases even:i%2=0
        · simp [even,show (i+1)%2≠0 by omega]
        · have ne:i≠0 := by omega
          rw [show -(i:Int)+1= -((i-1:Nat):Int) by omega,ih (i-1) (by omega)]
          simp [even,show (i+1)%2=0 by omega,show (i-1)%2=0 by omega]
    intro t ht
    simpa using step t 0 (by omega)

end Rule30BlackGap
#print axioms Rule30BlackGap.black_iff_checker

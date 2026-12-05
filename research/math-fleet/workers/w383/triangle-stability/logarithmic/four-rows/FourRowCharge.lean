import ConeSums

namespace Rule30FourRows
open Rule30TriangleStability Rule30TriangleSum

private def table : Array Nat := #[2,32,2,9,7,15,0,14,10,22,2,20,5,15,19,3,7,25,10,7,7,15,25,3,10,20,2,20,11,15,23,13,0,32,10,9,7,15,0,12,10,22,2,20,15,15,21,13,7,25,10,5,7,15,25,3,10,18,2,20,13,15,23,13]
def rank (a b c d e f : Bool) := table.getD (pack6 a b c d e f) 0
def signed (b : Bool) : Int := 5*(FourStrip.white b:Int)-2

theorem cap : ∀a b c d e f,rank a b c d e f≤32 := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem word_charge : ∀a b c d e f g : Bool,
    2*(bad a b c d e f g:Int)+(rank a b c d e f:Int) ≤
      4*signed b+5*signed (FourStrip.rule b c d)+
      3*signed (FourStrip.rule (FourStrip.rule b c d) (FourStrip.rule c d e) (FourStrip.rule d e f))+2*signed (FourStrip.rule (FourStrip.rule (FourStrip.rule a b c) (FourStrip.rule b c d) (FourStrip.rule c d e)) (FourStrip.rule (FourStrip.rule b c d) (FourStrip.rule c d e) (FourStrip.rule d e f)) (FourStrip.rule (FourStrip.rule c d e) (FourStrip.rule d e f) (FourStrip.rule e f g)))+
      (rank b c d e f g:Int) := by decide

def spatial (f : Int → Bool) (z : Int) := rank (f (z-1)) (f z)
  (f (z+1)) (f (z+2)) (f (z+3)) (f (z+4))

theorem four_charge (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (z : Int) :
    2*(rowBad (x t) z:Int)+(spatial (x t) z:Int) ≤
      4*signed (x t z)+5*signed (x (t+1) (z+1))+
      3*signed (x (t+2) (z+2))+2*signed (x (t+3) (z+2))+(spatial (x t) (z+1):Int) := by
  unfold rowBad spatial
  simp only [show t+3=t+2+1 by omega,show t+2=t+1+1 by omega,law,
    show z+1-1=z by omega,show z+2-1=z+1 by omega,show z+3-1=z+2 by omega,
    show z+4-1=z+3 by omega,show z+1+1=z+2 by omega,show z+2+1=z+3 by omega,
    show z+3+1=z+4 by omega,show z+4+1=z+5 by omega,show z+1+2=z+3 by omega,
    show z+1+3=z+4 by omega,show z+1+4=z+5 by omega]
  exact word_charge _ _ _ _ _ _ _

end Rule30FourRows
#print axioms Rule30FourRows.cap
#print axioms Rule30FourRows.word_charge
#print axioms Rule30FourRows.four_charge

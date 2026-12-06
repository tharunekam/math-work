import FourRowPeak

namespace Rule30ThreeRows
open Rule30TriangleStability Rule30TriangleSum Rule30TriangleLog Rule30FourRows

private def ranks : Array Nat := #[0,375,60,40,210,85,45,20,0,360,60,65,195,85,0,50,0,375,60,25,210,85,45,35,0,345,60,65,165,85,30,50,0,375,60,40,210,85,45,5,0,360,60,65,195,85,15,50,0,375,60,10,210,85,45,35,0,330,60,65,180,85,30,50]
def charge (a b c d e f : Bool) := ranks.getD (pack6 a b c d e f) 0

theorem rank_cap : ∀a b c d e f,charge a b c d e f≤375 := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem word_charge : ∀a b c d e f g : Bool,
    15*(bad a b c d e f g:Int)+(charge a b c d e f:Int)≤
      84*signed b+63*signed (FourStrip.rule b c d)+
      13*signed (FourStrip.rule (FourStrip.rule a b c) (FourStrip.rule b c d) (FourStrip.rule c d e))+
      (charge b c d e f g:Int) := by decide

def spatial3 (f : Int → Bool) (z : Int) := charge (f (z-1)) (f z)
  (f (z+1)) (f (z+2)) (f (z+3)) (f (z+4))

theorem local_charge (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (z : Int) :
    15*(rowBad (x t) z:Int)+(spatial3 (x t) z:Int)≤84*signed (x t z)+
      63*signed (x (t+1) (z+1))+13*signed (x (t+2) (z+1))+(spatial3 (x t) (z+1):Int) := by
  unfold rowBad spatial3
  simp only [show t+2=t+1+1 by omega,law,show z+1-1=z by omega,show z+2-1=z+1 by omega,
    show z+1+1=z+2 by omega,show z+2+1=z+3 by omega,show z+1+2=z+3 by omega,
    show z+1+3=z+4 by omega,show z+1+4=z+5 by omega]
  exact word_charge _ _ _ _ _ _ _

private theorem sum_charge (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (a : Int) (n : Nat) :
    15*(spanN (rowBad (x t)) a n:Int)+(spatial3 (x t) a:Int)≤
      84*spanI (fun z=>signed (x t z)) a n+
      63*spanI (fun z=>signed (x (t+1) z)) (a+1) n+
      13*spanI (fun z=>signed (x (t+2) z)) (a+1) n+(spatial3 (x t) (a+(n:Int)):Int) := by
  induction n with
  | zero => simp [spanN,spanI]
  | succ n ih =>
    have step:=local_charge x law t (a+(n:Int))
    simp only [spanN,spanI,Int.ofNat_add]
    rw [show a+((n+1:Nat):Int)=a+(n:Int)+1 by omega,
      show a+1+(n:Int)=a+(n:Int)+1 by omega]
    omega

theorem three_excess (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1))) (t : Nat) :
    15*(badRow x t:Int)≤84*rowExcess x t+63*rowExcess x (t+1)+13*rowExcess x (t+2)+731 := by
  let a:= -(t:Int)
  let n:=2*t+1
  have h:=sum_charge x law t a n
  change 15*(badRow x t:Int)+(spatial3 (x t) a:Int)≤_ at h
  have s0:=subrow x t 0 0 (by decide)
  have s1:=subrow x t 1 1 (by decide)
  have s2:=subrow x t 2 1 (by decide)
  simp only [Nat.add_zero,Int.ofNat_zero,Int.add_zero,Int.mul_zero] at s0
  have cap : spatial3 (x t) (a+(n:Int))≤375 := rank_cap _ _ _ _ _ _
  dsimp [a,n] at h cap
  omega

theorem three_peak (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int,z<0 → x 0 z=false) (s t : Nat) (old : rowThreshold s≤t) :
    ∃d : Nat,d<3 ∧ 45*(s:Int)-731≤160*rowExcess x (t+d) := by
  have finiteCharge:=three_excess x law t
  have enough : 3*(s:Int)≤(badRow x t:Int) := by exact_mod_cast (row_defect_log x law left s t old)
  apply Classical.byContradiction
  intro missing
  have below (d : Nat) (hd : d<3) : 160*rowExcess x (t+d)<45*(s:Int)-731 := by
    apply Classical.byContradiction
    intro high
    exact missing ⟨d,hd,by omega⟩
  have a:=below 0 (by decide)
  have b:=below 1 (by decide)
  have c:=below 2 (by decide)
  rw [Nat.add_zero] at a
  omega

end Rule30ThreeRows

namespace Rule30
theorem singleton_three_row_peak (s t : Nat) (old : Rule30TriangleLog.rowThreshold s≤t) :
    ∃d : Nat,d<3 ∧ 45*(s:Int)-731≤160*Rule30FourRows.rowExcess state (t+d) := by
  apply Rule30ThreeRows.three_peak state (fun _ _=>rfl) _ s t old
  intro z hz
  change decide (z=0)=false
  simp [ne_of_lt hz]
end Rule30

#print axioms Rule30ThreeRows.rank_cap
#print axioms Rule30ThreeRows.word_charge
#print axioms Rule30ThreeRows.local_charge
#print axioms Rule30ThreeRows.three_excess
#print axioms Rule30ThreeRows.three_peak
#print axioms Rule30.singleton_three_row_peak

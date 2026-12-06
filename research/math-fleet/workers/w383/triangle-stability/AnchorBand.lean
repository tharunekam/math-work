import DyadicBand
import PrefixBound
import SevenWedge

namespace Rule30TriangleBand
open Rule30LeftClocks

def moving (x : Nat → Int → Bool) (t j : Nat) := x t ((j:Int)-(t:Int))

private def padded (x : Nat → Int → Bool) (j t : Nat) := x t ((j:Int)-2-(t:Int))

theorem moving_rule (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t j : Nat) : moving x (t+1) (j+2)=
      FourStrip.rule (moving x t j) (moving x t (j+1)) (moving x t (j+2)) := by
  unfold moving
  rw [law]
  rw [show ((j+2:Nat):Int)-((t+1:Nat):Int)-1=(j:Int)-(t:Int) by omega,
    show ((j+2:Nat):Int)-((t+1:Nat):Int)=((j+1:Nat):Int)-(t:Int) by omega,
    show ((j+1:Nat):Int)-(t:Int)+1=((j+2:Nat):Int)-(t:Int) by omega]

private theorem rule_xor (a b c : Bool) : FourStrip.rule a b c = (a ^^ (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem padded_chain (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1))) :
    Chain (padded x) := by
  intro j t
  unfold padded
  rw [law]
  rw [show ((j+2:Nat):Int)-2-((t+1:Nat):Int)-1=(j:Int)-2-(t:Int) by omega,
    show ((j+2:Nat):Int)-2-((t+1:Nat):Int)=((j+1:Nat):Int)-2-(t:Int) by omega,
    show ((j+1:Nat):Int)-2-(t:Int)+1=((j+2:Nat):Int)-2-(t:Int) by omega]

  exact rule_xor _ _ _

private theorem clock_power (v : Nat → Nat → Bool) (n : Nat) :
    ∃ e : Nat, clock v n=2^e := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨e,eq⟩:=ih
    by_cases keep : EventuallyPeriodic (v (n+1)) (clock v n)
    · exact ⟨e,(clock_keep keep).trans eq⟩
    · exact ⟨e+1,by rw [clock_jump keep,eq,Nat.pow_succ,Nat.mul_comm]⟩

theorem bounded_band (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (R : Nat) :
    ∃ h : Nat, h≤2^(R+8) ∧ ∀ t, (R+8)*h≤t → ∃ i, i≤2*h ∧
      (defect (moving x t) (R+i)≠0 ∨ defect (moving x (t+h)) (R+i)≠0) := by
  let v:=padded x
  let n:=R+8
  let h:=clock v n
  have base (t : Nat) : v 0 t=false ∧ v 1 t=false := by
    constructor <;> apply Rule30SevenWedge.white_left x law left <;> omega
  have p:=prefix_bound v base (padded_chain x law) n
  obtain ⟨e,dyad⟩:=clock_power v n
  have nonfive : h%5≠0 := by dsimp [h]; rw [dyad]; exact dyadic_nonfive e
  refine ⟨h,clock_le_pow v n,?_⟩
  intro t age
  apply defect_band (moving x) (moving_rule x law) t R h nonfive
  intro i
  have each:=p (R+i.val+2) (by dsimp [n]; omega) t age
  change x (t+h) (((R+i.val+2:Nat):Int)-2-((t+h:Nat):Int))=
    x t (((R+i.val+2:Nat):Int)-2-(t:Int)) at each
  unfold moving
  rwa [show ((R+i.val+2:Nat):Int)-2=((R+i.val:Nat):Int) by omega] at each

theorem eventual_band (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (R : Nat) :
    ∃ h A : Nat, ∀ t, A≤t → ∃ i, i≤2*h ∧
      (defect (moving x t) (R+i)≠0 ∨ defect (moving x (t+h)) (R+i)≠0) := by
  obtain ⟨p,_,hp⟩:=bounded_band x law left R
  exact ⟨p,(R+8)*p,hp⟩

end Rule30TriangleBand
#print axioms Rule30TriangleBand.moving_rule
#print axioms Rule30TriangleBand.bounded_band
#print axioms Rule30TriangleBand.eventual_band

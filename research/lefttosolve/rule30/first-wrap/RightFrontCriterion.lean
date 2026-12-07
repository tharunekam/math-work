prelude
import SingletonFirstWrap

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw)

def front (x:Nat→Int→Bool) (j:Int) (t:Nat) := x t ((t:Int)-j)

theorem front_tick (x:Nat→Int→Bool) (ux:RuleLaw x) (j:Int) (t:Nat) :
    front x j (t+1)=(front x j t ^^ (front x (j-1) t || front x (j-2) t)) := by
  unfold front
  rw [ux]
  rw [show ((t+1:Nat):Int)-j-1=(t:Int)-j by omega,
      show ((t+1:Nat):Int)-j=(t:Int)-(j-1) by omega,
      show (t:Int)-(j-1)+1=(t:Int)-(j-2) by omega]

theorem even_character (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (m:Nat) (pos:0<m) :
    (x (2*m) 0=Rule30RingCount.ringRow (singleWord (2*m)) (2*m) 0) ↔
      ∀i:Nat,i<m→front x ((2*i+1:Nat):Int) (m+i)=false := by
  rw [first_wrap x ux seed _ (by omega)]
  constructor
  · intro all_ i small
    have v:=all_ (m+i) (by omega)
    simpa only [front,show (((m+i:Nat):Int)-((2*i+1:Nat):Int))=((2*m:Nat):Int)-1-((m+i:Nat):Int) by omega] using v
  · intro all_ t lt
    by_cases early:t<m
    · have v:=Rule30FirstArrival.empty_cone x ux 0 t (((2*m:Nat):Int)-1-(t:Int))
        (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
      simpa only [Nat.zero_add] using v
    · let i:=t-m
      have v:=all_ i (by dsimp [i];omega)
      change x (m+i) (((m+i:Nat):Int)-((2*i+1:Nat):Int))=false at v
      rw [show m+i=t by dsimp [i];omega,
          show (t:Int)-((2*i+1:Nat):Int)=((2*m:Nat):Int)-1-(t:Int) by dsimp [i];omega] at v
      exact v

theorem outer (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0)) (t:Nat) :
    front x 0 t=true := by
  have b:=Rule30FirstArrival.left_corner x ux 0 t (t:Int)
    (by rw [seed];simp) (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
  simpa only [front,Int.sub_zero,Nat.zero_add] using b

theorem first_two (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0)) (t:Nat) :
    front x 1 t=decide (t%2=1) ∧ front x 2 t=decide (t%2=1) := by
  induction t with
  | zero=>simp [front,seed]
  | succ t ih=>
    have a:=front_tick x ux 1 t
    have b:=front_tick x ux 2 t
    have bd:=outer x ux seed t
    simp only [show (1:Int)-1=0 by decide,show (2:Int)-2=0 by decide,bd,Bool.true_or,Bool.or_true,ih.1,ih.2] at a b
    by_cases odd:t%2=1
    · simp only [odd,decide_true,show (t+1)%2≠1 by omega,decide_false] at a b ⊢
      exact ⟨a,b⟩
    · simp only [odd,decide_false,show (t+1)%2=1 by omega,decide_true] at a b ⊢
      exact ⟨a,b⟩

theorem third (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0)) (t:Nat) :
    front x 3 t=decide (2≤t%4) := by
  induction t with
  | zero=>simp [front,seed]
  | succ t ih=>
    have b:=front_tick x ux 3 t
    have pair:=first_two x ux seed t
    rw [show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,pair.1,pair.2,ih] at b
    rw [b]
    have cases4 : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3:=by omega
    have mod2 : t%2=(t%4)%2 := (Nat.mod_mod_of_dvd t (by decide : 2∣4)).symm
    have mod4 : (t+1)%4=(t%4+1)%4:=by omega
    rw [mod2,mod4]
    rcases cases4 with h|h|h|h <;> rw [h] <;> decide

theorem not_multiple_eight (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (n:Nat) (res:n%8≠0) :
    x n 0≠Rule30RingCount.ringRow (singleWord n) n 0 := by
  by_cases odd:n%2=1
  · exact odd_first_wrap x ux seed n odd
  · let m:=n/2
    have eq:n=2*m:=by dsimp [m];omega
    intro same
    rw [eq] at same
    have all_:=(even_character x ux seed m (by dsimp [m];omega)).mp same
    by_cases low:m%2=1
    · have white:=all_ 0 (by omega)
      have one:front x 1 m=true:=by simpa only [low,decide_true] using (first_two x ux seed m).1
      simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at white
      exact Bool.noConfusion (one.symm.trans white)
    · have white:=all_ 1 (by dsimp [m] at *;omega)
      have one:front x 3 (m+1)=true:=by
        simpa only [show 2≤(m+1)%4 by dsimp [m] at *;omega,decide_true] using third x ux seed (m+1)
      change front x 3 (m+1)=false at white
      exact Bool.noConfusion (one.symm.trans white)

end Rule30FirstWrap
#print axioms Rule30FirstWrap.front_tick
#print axioms Rule30FirstWrap.even_character
#print axioms Rule30FirstWrap.outer
#print axioms Rule30FirstWrap.first_two
#print axioms Rule30FirstWrap.third
#print axioms Rule30FirstWrap.not_multiple_eight

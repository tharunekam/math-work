prelude
import AdjacentDelay
import PairedRecords

namespace Rule30EightColumnCorridor
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front west west_tick)
open Rule30PairedRecords (Agrees)

/-- Recover a temporal column farther west from the two columns immediately to its east. -/
def recover (u v : Nat→Bool) : Nat→Nat→Bool
  | 0,t=>u t
  | 1,t=>v t
  | j+2,t=>recover u v j (t+1) ^^ (recover u v (j+1) t || recover u v j t)

private theorem cancel (a b : Bool) : ((a ^^ b) ^^ b)=a := by cases a <;> cases b <;> rfl

theorem reconstruct (x : Nat→Int→Bool) (ux : RuleLaw x) (D : Int) (start : Nat) :
    ∀j t : Nat, recover (fun i=>west x D (start+i)) (fun i=>west x (D-1) (start+i)) j t=
      west x (D-(j:Int)) (start+t)
  | 0,t=>by simp [recover]
  | 1,t=>by simp [recover]
  | j+2,t=>by
    rw [recover,reconstruct x ux D start j (t+1),reconstruct x ux D start (j+1) t,reconstruct x ux D start j t,
      show start+(t+1)=(start+t)+1 by omega,west_tick x ux]
    rw [show D-(j:Int)-1=D-((j+1:Nat):Int) by omega,cancel]
    congr 1;omega

/-- For an eight-column white corridor, 011 followed by either bit, and 1000, are impossible. -/
private theorem words (u v : Nat→Bool) (w : ∀i:Fin 5,u i.val=false)
    (far : recover u v 8 0=false) :
    (v 0=false → v 1=true → v 2=false) ∧ (v 0=true → v 1=false → v 2=false → v 3=true) := by
  have w0:=w 0;have w1:=w 1;have w2:=w 2;have w3:=w 3;have w4:=w 4
  change u 0=false at w0
  change u 1=false at w1
  change u 2=false at w2
  change u 3=false at w3
  change u 4=false at w4
  cases a:v 0 <;> cases b:v 1 <;> cases c:v 2 <;> cases d:v 3 <;>
    simp_all [recover]

def adjacent (x : Nat→Int→Bool) (m t : Nat) : Bool := west x ((2*m:Nat)+6:Int) t

/-- Constraints on the even diagonal from two actual first-wrap equalities eight circumferences apart. -/
theorem local_words (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m t : Nat) (pos : 0<m) (early : t<2*m) (l : Agrees x m) (r : Agrees x (m+4)) :
    (adjacent x m t=false → adjacent x m (t+1)=true → adjacent x m (t+2)=false) ∧
    (adjacent x m t=true → adjacent x m (t+1)=false → adjacent x m (t+2)=false →
      adjacent x m (t+3)=true) := by
  let D:Int:=(2*m:Nat)+7
  let u:=fun i:Nat=>west x D (t+i)
  let v:=fun i:Nat=>west x (D-1) (t+i)
  have westWhite:=(Rule30FirstWrap.first_wrap x ux seed (2*m) (by omega)).mp l
  have eastWhite:=(Rule30FirstWrap.first_wrap x ux seed (2*(m+4)) (by omega)).mp r
  have uw (i:Fin 5) : u i.val=false := by
    have h:=eastWhite (t+i.val) (by have :=i.isLt;omega)
    simpa only [u,west,show D=(((2*(m+4):Nat):Int)-1) by dsimp [D];omega] using h
  have z:=reconstruct x ux D t 8 0
  have far : recover u v 8 0=false := by
    rw [z]
    have h:=westWhite t early
    simpa only [west,Nat.add_zero,show D-((8:Nat):Int)=((2*m:Nat):Int)-1 by dsimp [D];omega] using h
  have both:=words u v uw far
  simpa only [v,adjacent,Nat.add_zero,show D-1=((2*m:Nat):Int)+6 by dsimp [D];omega] using both

theorem no_adjacent_black (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m t : Nat) (pos : 0<m) (inside : t≤2*m) (l : Agrees x m) (r : Agrees x (m+4)) :
    adjacent x m t=true → adjacent x m (t+1)=false := by
  induction t with
  | zero=>simp [adjacent,west,seed];omega
  | succ t ih=>
    intro hit
    cases prev:adjacent x m t
    · exact (local_words x ux seed m t pos (by omega) l r).1 prev hit
    · exact False.elim (Bool.noConfusion (hit.symm.trans (ih (by omega) prev)))

/-- Consecutive even sampled columns cannot both be black when the two half-sizes really agree. -/
theorem even_record_pair (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m i : Nat) (age : i+3≤m) (l : Agrees x m) (r : Agrees x (m+4)) :
    front x ((2*i:Nat):Int) (m+3+i)=true →
    front x ((2*(i+1):Nat):Int) (m+3+(i+1))=false := by
  have h:=no_adjacent_black x ux seed m (m+3+i) (by omega) (by omega) l r
  simpa only [adjacent,west,front,show ((2*m:Nat):Int)+6-((m+3+i:Nat):Int)=
      ((m+3+i:Nat):Int)-((2*i:Nat):Int) by omega,
    show m+3+i+1=m+3+(i+1) by omega,
    show ((2*m:Nat):Int)+6-((m+3+(i+1):Nat):Int)=((m+3+(i+1):Nat):Int)-((2*(i+1):Nat):Int) by omega] using h

end Rule30EightColumnCorridor
#print axioms Rule30EightColumnCorridor.reconstruct
#print axioms Rule30EightColumnCorridor.local_words
#print axioms Rule30EightColumnCorridor.no_adjacent_black
#print axioms Rule30EightColumnCorridor.even_record_pair

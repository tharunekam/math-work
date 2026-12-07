prelude
import PairedRecords

namespace Rule30DiagonalReturn
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front)
open Rule30PairedRecords (Agrees)

abbrev Profile := (Nat→Bool) × (Nat→Bool)

def odd (x : Nat→Int→Bool) (m i : Nat) := front x ((2*i:Nat)-1:Int) (m+i)
def even (x : Nat→Int→Bool) (m i : Nat) := front x ((2*i:Nat):Int) (m+i)
def profile (x : Nat→Int→Bool) (m : Nat) : Profile := (odd x m,even x m)

def newOdd (a b : Nat→Bool) : Nat→Bool
  | 0=>a 0
  | i+1=>a (i+1) ^^ (b i || a i)
def newEven (a b : Nat→Bool) : Nat→Bool
  | 0=>b 0
  | i+1=>b (i+1) ^^ (newOdd a b (i+1) || b i)
def step (p : Profile) : Profile := (newOdd p.1 p.2,newEven p.1 p.2)
def run : Nat→Profile→Profile
  | 0,p=>p
  | d+1,p=>run d (step p)

private theorem cancel (u v : Bool) : (u ^^ v ^^ v)=u := by cases u <;> cases v <;> rfl

theorem edge (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0)) (m : Nat) :
    odd x m 0=false ∧ even x m 0=true := by
  constructor
  · unfold odd front;change x m ((m:Int)-(-1))=false
    have h:=Rule30FirstArrival.empty_cone x ux 0 m ((m:Int)+1)
      (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
    simpa only [Nat.zero_add,show (m:Int)-(-1)=(m:Int)+1 by omega] using h
  · exact Rule30FirstWrap.outer x ux seed _

private theorem back_odd (x : Nat→Int→Bool) (ux : RuleLaw x) (m i : Nat) :
    newOdd (odd x (m+1)) (even x (m+1)) (i+1)=odd x m (i+1) := by
  simp only [newOdd,odd,even]
  rw [show m+1+(i+1)=m+(i+1)+1 by omega,Rule30FirstWrap.front_tick x ux,
      show ((2*(i+1):Nat):Int)-1-1=((2*i:Nat):Int) by omega,
      show ((2*(i+1):Nat):Int)-1-2=((2*i:Nat):Int)-1 by omega,
      show m+1+i=m+(i+1) by omega,cancel]

theorem backward (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) : step (profile x (m+1))=profile x m := by
  apply Prod.ext
  · funext i;cases i with
    | zero=>exact (edge x ux seed (m+1)).1.trans (edge x ux seed m).1.symm
    | succ i=>exact back_odd x ux m i
  · funext i;cases i with
    | zero=>exact (edge x ux seed (m+1)).2.trans (edge x ux seed m).2.symm
    | succ i=>
      change (even x (m+1) (i+1) ^^ (newOdd (odd x (m+1)) (even x (m+1)) (i+1) || even x (m+1) i))=even x m (i+1)
      rw [back_odd x ux];unfold odd even
      rw [show m+1+(i+1)=m+(i+1)+1 by omega,Rule30FirstWrap.front_tick x ux,
          show ((2*(i+1):Nat):Int)-2=((2*i:Nat):Int) by omega,
          show m+1+i=m+(i+1) by omega,cancel]

theorem travel (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m d : Nat) : run d (profile x (m+d))=profile x m := by
  induction d with | zero=>rfl | succ d ih=>rw [run,Nat.add_succ,backward x ux seed,ih]

def same (k : Nat) (p q : Profile) := ∀i,i≤k→p.1 i=q.1 i ∧ p.2 i=q.2 i

private theorem local_step (k : Nat) (p q : Profile) (h : same k p q) : same k (step p) (step q) := by
  intro i hi
  cases i with
  | zero=>exact h 0 hi
  | succ i=>
    have a:=h i (by omega);have b:=h (i+1) hi
    simp only [step,newOdd,newEven,a.1,a.2,b.1,b.2,and_self]

theorem locality (k d : Nat) (p q : Profile) (h : same k p q) : same k (run d p) (run d q) := by
  induction d generalizing p q with
  | zero=>exact h
  | succ d ih=>exact ih _ _ (local_step k p q h)

theorem white (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m i : Nat) (bound : i≤m+1) (a : Agrees x (m+1)) : odd x m i=false := by
  cases i with
  | zero=>exact (edge x ux seed m).1
  | succ i=>
    have z:=((Rule30FirstWrap.even_character x ux seed (m+1) (by omega)).mp a) i (by omega)
    simpa only [odd,show ((2*(i+1):Nat):Int)-1=((2*i+1:Nat):Int) by omega,
      show m+(i+1)=m+1+i by omega] using z

/-- If two half-sizes separated by d both correct, the truncated two-track map brings some
odd second row from the all-white first-row section back into that section after d iterations. -/
theorem return_section (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m d k : Nat) (bound : k≤m+1) (l : Agrees x (m+1)) (r : Agrees x (m+d+1)) :
    ∃v:Nat→Bool,v 0=true ∧ ∀i,i≤k→(run d (fun _=>false,v)).1 i=false := by
  let v:=even x (m+d)
  refine ⟨v,(edge x ux seed (m+d)).2,?_⟩
  have agreeOn:same k (fun _=>false,v) (profile x (m+d)):=by
    intro i hi
    exact ⟨(white x ux seed (m+d) i (by omega) r).symm,rfl⟩
  have out:=locality k d _ _ agreeOn
  rw [travel x ux seed] at out
  intro i hi
  exact ((out i hi).1).trans (white x ux seed m i (by omega) l)

end Rule30DiagonalReturn
#print axioms Rule30DiagonalReturn.backward
#print axioms Rule30DiagonalReturn.travel
#print axioms Rule30DiagonalReturn.locality
#print axioms Rule30DiagonalReturn.return_section

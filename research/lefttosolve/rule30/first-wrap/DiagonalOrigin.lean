prelude
import DiagonalReturn

namespace Rule30DiagonalOrigin
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front)
open Rule30DiagonalReturn (Profile odd even profile newOdd newEven run step same)

def initial : Profile := (fun _=>false,fun i=>decide (i=0))

private theorem left (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0)) (t : Nat) :
    x t (-(t:Int))=true := by
  have h:=Rule30FirstArrival.right_corner x ux 0 t (-(t:Int)) (by rw [seed];simp;omega)
    (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
  simpa only [Nat.zero_add] using h

private theorem ev (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0)) (i : Nat) :
    even x 0 i=true := by
  unfold even front
  simpa only [Nat.zero_add,show (i:Int)-((2*i:Nat):Int)=-(i:Int) by omega] using left x ux seed i

private theorem od (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0)) (i : Nat) :
    odd x 0 (i+1)=true := by
  unfold odd front
  rw [Nat.zero_add,show ((i+1:Nat):Int)-(((2*(i+1):Nat):Int)-1)=-(i:Int) by omega,ux,left x ux seed]
  have w:=Rule30FirstArrival.empty_cone x ux 0 i (-(i:Int)-1)
    (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
  simp only [Nat.zero_add] at w
  rw [w];rfl

/-- The time-reversed diagonal trajectory starts from an explicitly fixed pair of rows. -/
theorem origin (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0)) :
    step (profile x 0)=initial := by
  apply Prod.ext
  · funext i;cases i with
    | zero=>exact (Rule30DiagonalReturn.edge x ux seed 0).1
    | succ i=>simp only [step,profile,newOdd,initial,ev x ux seed,od x ux seed,Bool.true_or];rfl
  · funext i;cases i with
    | zero=>exact (Rule30DiagonalReturn.edge x ux seed 0).2
    | succ i=>simp only [step,profile,newEven,newOdd,initial,ev x ux seed,od x ux seed,
        Bool.true_or,Bool.true_xor,Bool.not_true,Bool.false_or];rfl

theorem advance (d : Nat) (p : Profile) : run (d+1) p=step (run d p) := by
  induction d generalizing p with
  | zero=>rfl
  | succ d ih=>exact ih (step p)

theorem to_origin (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) : run (m+1) (profile x m)=initial := by
  rw [advance]
  have t:=Rule30DiagonalReturn.travel x ux seed 0 m
  rw [Nat.zero_add] at t
  rw [t,origin x ux seed]

private theorem undo {a b v : Bool} (eq : (a ^^ v)=(b ^^ v)) : a=b := by
  cases a <;> cases b <;> cases v <;> simp_all

theorem inverse_local (k : Nat) (p q : Profile) (eq : same k (step p) (step q)) : same k p q := by
  intro i hi
  induction i with
  | zero=>exact eq 0 hi
  | succ i ih=>
    obtain ⟨oa,ob⟩:=ih (by omega)
    obtain ⟨na,nb⟩:=eq (i+1) hi
    change newOdd p.1 p.2 (i+1)=newOdd q.1 q.2 (i+1) at na
    have newO:=na
    simp only [newOdd,oa,ob] at na
    change (p.2 (i+1) ^^ (newOdd p.1 p.2 (i+1) || p.2 i))=
      (q.2 (i+1) ^^ (newOdd q.1 q.2 (i+1) || q.2 i)) at nb
    rw [newO,ob] at nb
    exact ⟨undo na,undo nb⟩

end Rule30DiagonalOrigin
#print axioms Rule30DiagonalOrigin.origin
#print axioms Rule30DiagonalOrigin.to_origin
#print axioms Rule30DiagonalOrigin.inverse_local

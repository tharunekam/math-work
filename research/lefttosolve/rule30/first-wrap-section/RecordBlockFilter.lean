prelude
import PhaseBijection
import PhaseHalving

namespace Rule30RecordBlockFilter
open Rule30RecordSampling (Complements)
open Rule30WrapPhase (total weight)

def per (f : Nat→Bool) (r : Nat) := ∀t,f (t+2^r)=f t
def mass (f : Nat→Bool) (r : Nat) := total (fun t=>weight (f t)) (2^r)

private theorem split (f : Nat→Nat) (a b : Nat) :
    total f (a+b)=total f a+total (fun i=>f (a+i)) b := by
  induction b with | zero=>simp [total] | succ b ih=>rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem combine (f g : Nat→Nat) (n : Nat) :
    total f n+total g n=total (fun i=>f i+g i) n := by
  induction n with | zero=>rfl | succ n ih=>simp only [total];omega

private theorem two (r : Nat) : 2^(r+1)=2^r+2^r:=by rw [Nat.pow_succ];omega

theorem per_next (f : Nat→Bool) (r : Nat) (h:per f r) : per f (r+1) := by
  intro t
  rw [two,←Nat.add_assoc,h,h]

theorem mass_next (f : Nat→Bool) (r : Nat) (h:per f r) : mass f (r+1)=2*mass f r := by
  unfold mass
  rw [two,split]
  have eq:(fun i=>weight (f (2^r+i)))=(fun i=>weight (f i)):=by
    funext i;rw [Nat.add_comm (2^r) i,h]
  rw [eq]
  omega

def wordMatch (bits : Nat→Nat→Bool) (r : Nat) (target : Nat→Bool) : Nat→Nat→Bool
  | 0,_=>true
  | j+1,t=>wordMatch bits r target j t && (bits (r+j) t == target j)

def select (f g : Nat→Bool) := fun t=>f t && g t
def reject (f g : Nat→Bool) := fun t=>f t && !g t

theorem match_iff (bits : Nat→Nat→Bool) (r : Nat) (target : Nat→Bool) (j t : Nat) :
    wordMatch bits r target j t=true ↔ ∀h,h<j→bits (r+h) t=target h := by
  induction j with
  | zero=>simp [wordMatch]
  | succ j ih=>
    rw [wordMatch,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨prev,last⟩ h lt
      by_cases eq:h=j
      · subst h;exact last
      · exact prev _ (by omega)
    · intro all
      exact ⟨fun h lt=>all _ (by omega),all j (by omega)⟩

private theorem sel_step (bits : Nat→Nat→Bool) (r : Nat) (a : Bool) (f : Nat→Bool)
    (law : Complements bits) (old : per f r) :
    mass (select f (fun t=>bits r t==a)) (r+1)=mass f r :=
  by
    unfold mass
    rw [two,split,combine]
    apply congrArg (fun g => total g (2^r))
    funext i
    unfold select
    dsimp only
    rw [Nat.add_comm (2^r) i,old,law]
    cases f i <;> cases bits r i <;> cases a <;> rfl

private theorem per_bit (bits : Nat→Nat→Bool) (r : Nat) (law : Complements bits) : per (bits r) (r+1) := by
  intro t
  rw [two,←Nat.add_assoc,law,law,Bool.not_not]

theorem match_period (bits : Nat→Nat→Bool) (law : Complements bits)
    (r : Nat) (target : Nat→Bool) (j : Nat) : per (wordMatch bits r target j) (r+j) := by
  induction j with
  | zero=>intro t;rfl
  | succ j ih=>
    have left:=per_next _ _ ih
    have right:=per_bit bits (r+j) law
    intro t
    change (_ && (_ == _))=(_ && (_ == _))
    rw [show r+(j+1)=r+j+1 by omega,left,right]

theorem per_extend (f : Nat→Bool) (r j : Nat) (h:per f r) : per f (r+j) := by
  induction j with | zero=>exact h | succ j ih=>exact per_next _ _ ih

theorem one_word (bits : Nat→Nat→Bool) (law : Complements bits)
    (f : Nat→Bool) (r : Nat) (old : per f r) (target : Nat→Bool) (j : Nat) :
    mass (select f (wordMatch bits r target j)) (r+j)=mass f r := by
  induction j with
  | zero=>
    have eq:select f (wordMatch bits r target 0)=f:=by funext t;simp [select,wordMatch]
    rw [eq,Nat.add_zero]
  | succ j ih=>
    have repeated:per (select f (wordMatch bits r target j)) (r+j):=by
      intro t
      unfold select
      rw [per_extend f r j old,match_period bits law]
    have eq:select f (wordMatch bits r target (j+1))=
        select (select f (wordMatch bits r target j)) (fun t=>bits (r+j) t==target j):=by
      funext t;simp [select,wordMatch,Bool.and_assoc]
    rw [eq,Nat.add_succ,sel_step _ _ _ _ law repeated,ih]

theorem rest (bits : Nat→Nat→Bool) (law : Complements bits) (f : Nat→Bool) (r : Nat)
    (old : per f r) (target : Nat→Bool) (j : Nat) :
    mass (reject f (wordMatch bits r target j)) (r+j)=(2^j-1)*mass f r := by
  have tall:mass f (r+j)=2^j*mass f r:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [Nat.add_succ,mass_next _ _ (per_extend f r j old),ih,Nat.pow_succ]
                 rw [←Nat.mul_assoc,Nat.mul_comm 2 (2^j)]
  have sum: mass (select f (wordMatch bits r target j)) (r+j)+
      mass (reject f (wordMatch bits r target j)) (r+j)=mass f (r+j):=by
    unfold mass
    rw [combine]
    apply congrArg (fun g=>total g (2^(r+j)))
    funext t;unfold select reject;cases f t <;> cases wordMatch bits r target j t <;> rfl
  rw [one_word _ law _ _ old,tall] at sum
  have positive:=Nat.two_pow_pos j
  have diff:(2^j-1)*mass f r+mass f r=2^j*mass f r:=by
    calc _ = (2^j-1+1)*mass f r := (Nat.succ_mul _ _).symm
         _ = _ := congrArg (fun z=>z*mass f r) (show 2^j-1+1=2^j by omega)
  omega

end Rule30RecordBlockFilter
#print axioms Rule30RecordBlockFilter.match_iff
#print axioms Rule30RecordBlockFilter.one_word
#print axioms Rule30RecordBlockFilter.rest

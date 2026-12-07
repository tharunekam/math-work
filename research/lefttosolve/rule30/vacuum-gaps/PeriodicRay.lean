import RunParser
import HalflineSupport

/-! An infinite periodic right output ray allows periodic continuation of its
preimage up to the exact left endpoint dictated by the light cone. -/
namespace Rule30Ray
open Rule30VacuumParser
open Rule30PairSeparation (RuleLaw)

def Ray (row : Int→Bool) (L : Int) (p : Nat) :=
  ∀i, L≤i → row (i+(p:Int))=row i

def it (f : Pair→Pair) : Nat→Pair→Pair
  | 0,s=>s
  | n+1,s=>it f n (f s)

private def table (a b c d i : Pair) : Pair :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

set_option maxHeartbeats 10000000 in
private theorem table_loop : ∀a b c d s : Pair, it (table a b c d) 16 s=it (table a b c d) 4 s := by
  decide +kernel

theorem four_state_cycle (f : Pair→Pair) (s : Pair) : it f 16 s=it f 4 s := by
  have same : table (f 0) (f 1) (f 2) (f 3)=f := by
    funext i
    by_cases a : i=0
    · simp [table,a]
    by_cases b : i=1
    · simp [table,b]
    by_cases c : i=2
    · simp [table,c]
    have z : i.val≠0 := fun h=>a (Fin.ext h)
    have o : i.val≠1 := fun h=>b (Fin.ext h)
    have t : i.val≠2 := fun h=>c (Fin.ext h)
    have d : i=3 := by apply Fin.ext; have r:=i.isLt; omega
    simp [table,d]
  rw [←same]
  exact table_loop _ _ _ _ _

theorem inverse_orbit_cycle (f : Pair→Pair) (v : Nat→Pair) (back : ∀j, f (v (j+1))=v j) :
    v 12=v 0 := by
  have down (n j : Nat) : it f n (v (j+n))=v j := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      change it f n (f (v (j+(n+1))))=v j
      rw [show j+(n+1)=(j+n)+1 by omega,back,ih]
  have a:=down 16 0
  have b:=down 4 12
  have e:=four_state_cycle f (v 16)
  exact b.symm.trans (e.symm.trans a)

def boundary (x : Int→Bool) (i : Int) := pair (x i) (x (i+1))

def backWord (y : Int→Bool) : Nat→Int→Pair→Pair
  | 0,_,s=>s
  | n+1,i,s=>backWord y n i (tr (y (i+(n:Int)+1)) s)

theorem actual (x y : Int→Bool)
    (law : ∀i, y i=(x (i-1) ^^ (x i || x (i+1))))
    (n : Nat) (i : Int) : backWord y n i (boundary x (i+(n:Int)))=boundary x i := by
  induction n with
  | zero => simp [backWord,boundary]
  | succ n ih =>
    change backWord y n i (tr (y (i+(n:Int)+1)) (boundary x (i+((n+1:Nat):Int))))=_
    rw [show i+((n+1:Nat):Int)=i+(n:Int)+1 by omega,law]
    have e:=local_left (x (i+(n:Int))) (x (i+(n:Int)+1)) (x (i+(n:Int)+1+1))
    rw [show i+(n:Int)+1-1=i+(n:Int) by omega]
    change backWord y n i
      (tr (x (i+(n:Int)) ^^ (x (i+(n:Int)+1) || x (i+(n:Int)+1+1)))
        (pair (x (i+(n:Int)+1)) (x (i+(n:Int)+1+1))))=_
    rw [e]
    exact ih

theorem blocks (y : Int→Bool) {L : Int} {p : Nat} (per : Ray y L p)
    (n : Nat) (i : Int) (start : L≤i+1) : backWord y n (i+(p:Int))=backWord y n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    change backWord y n (i+(p:Int)) (tr (y (i+(p:Int)+(n:Int)+1)) s)=_
    rw [ih,show i+(p:Int)+(n:Int)+1=(i+(n:Int)+1)+(p:Int) by omega,per _ (by omega)] <;> rfl

private theorem first_bit : ∀a b c d : Bool, pair a b=pair c d → a=c := by decide

theorem predecessor_ray (x y : Int→Bool)
    (law : ∀i, y i=(x (i-1) ^^ (x i || x (i+1))))
    {L : Int} {p : Nat} (per : Ray y L p) : Ray x (L-1) (12*p) := by
  intro i li
  let pos:=fun j : Nat=>i+((j*p:Nat):Int)
  have pos0 : pos 0=i := by simp [pos]
  have succ (j : Nat) : pos (j+1)=pos j+(p:Int) := by
    change i+(((j+1)*p:Nat):Int)=i+((j*p:Nat):Int)+(p:Int)
    rw [Nat.succ_mul]
    omega
  have eq (j : Nat) : backWord y p (pos j)=backWord y p i := by
    induction j with
    | zero => rw [pos0]
    | succ j ih =>
      rw [succ,blocks y per p (pos j) (by change L≤i+((j*p:Nat):Int)+1; omega),ih]
  let v:=fun j=>boundary x (pos j)
  have step (j : Nat) : backWord y p i (v (j+1))=v j := by
    change backWord y p i (boundary x (pos (j+1)))=boundary x (pos j)
    rw [succ,←eq j]
    exact actual x y law p (pos j)
  have closed:=inverse_orbit_cycle (backWord y p i) v step
  change boundary x (pos 12)=boundary x (pos 0) at closed
  rw [pos0] at closed
  exact first_bit _ _ _ _ closed

theorem pull (x : Nat→Int→Bool) (law : RuleLaw x) (t a : Nat) (L : Int) (p : Nat)
    (per : Ray (x (a+t)) L p) : Ray (x a) (L-(t:Int)) (p*12^t) := by
  induction t generalizing L p with
  | zero => simpa using per
  | succ t ih =>
    have q:=predecessor_ray (x (a+t)) (x (a+t+1)) (law (a+t))
      (show Ray (x (a+t+1)) L p from per)
    have lower:=ih (L-1) (12*p) q
    rw [show L-1-(t:Int)=L-((t+1:Nat):Int) by omega] at lower
    have mul : (12*p)*12^t=p*12^(t+1) := by rw [Nat.pow_succ]; ac_rfl
    rwa [mul] at lower

end Rule30Ray
#print axioms Rule30Ray.four_state_cycle
#print axioms Rule30Ray.inverse_orbit_cycle
#print axioms Rule30Ray.predecessor_ray
#print axioms Rule30Ray.pull

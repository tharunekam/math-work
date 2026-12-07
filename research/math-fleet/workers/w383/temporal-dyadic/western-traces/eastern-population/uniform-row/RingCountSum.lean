prelude
import RingCompletions

namespace Rule30RingCount
open Rule30RingOverlap (compatible exceptional finalIndex)

def sumFirst : Nat → (Nat→Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0+sumFirst n (fun i=>f (i+1))

private theorem congr_sum (n:Nat) (f g:Nat→Nat) (eq:∀i,i<n→f i=g i) :
    sumFirst n f=sumFirst n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,eq 0 (by omega)]
    exact congrArg _ (ih _ _ (fun i hi=>eq (i+1) (by omega)))

private theorem split_sum (n m:Nat) (f:Nat→Nat) :
    sumFirst (n+m) f=sumFirst n f+sumFirst m (fun i=>f (n+i)) := by
  induction n generalizing f with
  | zero => simp [sumFirst]
  | succ n ih =>
    rw [Nat.succ_add,sumFirst,sumFirst,ih]
    have eq:=congr_sum m (fun i=>f (n+i+1)) (fun i=>f (n+1+i)) (by intro i _;rw [show n+i+1=n+1+i by omega])
    rw [eq];omega

private theorem geometric (n:Nat) :
    1+sumFirst n (fun i=>2^(n-(i+1)))=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst]
    have eq:=congr_sum n (fun i=>2^(n+1-(i+1+1))) (fun i=>2^(n-(i+1))) (by
      intro i _;rw [show n+1-(i+1+1)=n-(i+1) by omega])
    rw [eq,Nat.pow_succ]
    simp only [Nat.zero_add,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    omega

private theorem indicator_sum (n t:Nat) :
    sumFirst n (fun i=>indicator (i=t))=indicator (t<n) := by
  classical
  induction n generalizing t with
  | zero => simp [sumFirst,indicator]
  | succ n ih =>
    rw [sumFirst]
    cases t with
    | zero =>
      have eq:=congr_sum n (fun i=>indicator (i+1=0)) (fun i=>indicator (i=n)) (by
        intro i hi;simp [indicator,show i≠n by omega])
      rw [eq,ih]
      simp [indicator]
    | succ t =>
      have eq:=congr_sum n (fun i=>indicator (i+1=t+1)) (fun i=>indicator (i=t))
        (by intro i _;apply congrArg indicator;apply propext;omega)
      rw [eq,ih]
      simp [indicator,show (t+1<n+1) ↔ t<n by omega]

/-- The row with no eastern black is the all-white ring. Every other
white-center row is indexed by its first eastern black d, 1≤d<n. -/
noncomputable def whiteCount (n k:Nat) :=
  1+sumFirst (n-1) (fun i=>contribution n k (i+1))

theorem white_count (n k:Nat) (kp:0<k) (kn:k≤n) :
    whiteCount n k=2^(n-k)+indicator (exceptional n<k) := by
  classical
  let a:=n-k
  let b:=k-1
  let f:=fun i=>contribution n k (i+1)
  have total:a+b=n-1 := by dsimp [a,b];omega
  change 1+sumFirst (n-1) f=_
  rw [←total,split_sum]
  have small:=congr_sum a f (fun i=>2^(a-(i+1))) (by
    intro i hi
    dsimp [f,a] at *
    rw [count_distance n k (i+1) kp (by omega) (by omega),if_pos (by omega)]
    congr 1 <;> omega)
  rw [small]
  have one:=geometric a
  by_cases yes_:exceptional n<k
  · let D:=n-finalIndex n k
    have ok:compatible n k D :=
      (Rule30RingOverlap.unique_overlap n k D (by omega) kp kn).mpr ⟨yes_,rfl⟩
    obtain ⟨_,Dn,over,_,_⟩:=ok
    have eligible : a<D := by dsimp [a] at *;omega
    let j:=D-(a+1)
    have ji:j<b := by dsimp [a,b,j] at *;omega
    have sums:=congr_sum b (fun i=>f (a+i)) (fun i=>indicator (i=j)) (by
      intro i hi
      change contribution n k (a+i+1)=_
      rw [count_distance n k (a+i+1) kp (by omega) (by dsimp [a,b] at *;omega),
        if_neg (by dsimp [a] at *;omega)]
      have form:=Rule30RingOverlap.unique_overlap n k (a+i+1) (by omega) kp kn
      congr 1
      rw [form]
      apply propext
      change (exceptional n<k ∧ a+i+1=D) ↔ i=j
      dsimp [j];omega)
    rw [sums,indicator_sum]
    simp [indicator,yes_,ji]
    change 1+(sumFirst a (fun i=>2^(a-(i+1)))+1)=2^a+1
    rw [←Nat.add_assoc,one]
  · have sums:=congr_sum b (fun i=>f (a+i)) (fun i=>indicator (i=b)) (by
      intro i hi
      change contribution n k (a+i+1)=_
      rw [count_distance n k (a+i+1) kp (by omega) (by dsimp [a,b] at *;omega),
        if_neg (by dsimp [a] at *;omega)]
      have form:=Rule30RingOverlap.unique_overlap n k (a+i+1) (by omega) kp kn
      simp [indicator,form,yes_,show i≠b by omega])
    rw [sums,indicator_sum]
    simp [indicator,yes_]
    exact one

end Rule30RingCount
#print axioms Rule30RingCount.white_count

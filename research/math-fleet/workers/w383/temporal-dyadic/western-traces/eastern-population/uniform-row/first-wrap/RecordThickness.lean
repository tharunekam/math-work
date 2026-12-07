prelude
import SparsePairs
import PulseCensus

namespace Rule30RecordThickness
open Rule30PairSeparation (RuleLaw)
open Rule30WrapPhase (weight total)
open Rule30SparsePairs (mass sparse pairAt)
open Rule30DyadicCoordinates (record)
open Rule30SectionDensity (correct)

/-- Consecutive dyadic records can occupy a run of even sites of any prescribed length. -/
def thick (x : Nat→Int→Bool) : Prop :=
  ∀L:Nat,∃r z,∀j,j<L→record x (2^(r+j))=2*(z+j)

private theorem split (f : Nat→Nat) (a b : Nat) : total f (a+b)=total f a+total (fun i=>f (a+i)) b := by
  induction b with | zero=>simp [total] | succ b ih=>rw [Nat.add_succ,total,total,ih];omega

private theorem unit_bound (f : Nat→Bool) (N : Nat) : mass f N≤N := by
  induction N with
  | zero=>exact Nat.zero_le _
  | succ N ih=>
    have h:weight (f N)≤1:=by cases f N <;> decide
    exact Nat.add_le_add ih h

private theorem window_sparse (f : Nat→Bool)
    (windows : ∀k:Nat,∃age p cap,0<p ∧ k*cap≤p ∧
      ∀a,age≤a→mass (fun i=>f (a+i)) p≤cap) : sparse f := by
  intro k
  obtain ⟨a,p,c,pos,low,all⟩:=windows (2*k)
  have blocks (q:Nat) : mass f (a+q*p)≤a+q*c:=by
    induction q with
    | zero=>simpa using unit_bound f a
    | succ q ih=>
      have h:=all (a+q*p) (by omega)
      unfold mass at *
      dsimp only at h
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,split]
      omega
  refine ⟨a+2*k*(a+p),?_⟩
  intro N lim
  let q:=(N-a)/p
  let b:=(N-a)%p
  have exact_:q*p+b=N-a:=by dsimp [q,b];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  have h:=split (fun i=>weight (f i)) (a+q*p) b
  have end_:a+q*p+b=N:=by omega
  rw [end_] at h
  have bb:=unit_bound (fun i=>f (a+q*p+i)) b
  have bl:=blocks q
  have short:b<p:=Nat.mod_lt _ pos
  unfold mass at bb bl
  dsimp only at bb
  have upper:mass f N≤(a+p)+q*c:=by unfold mass;omega
  have scale:=Nat.mul_le_mul_left (2*k) upper
  rw [Nat.mul_add,Nat.mul_left_comm (2*k) q c] at scale
  have hi:=Nat.mul_le_mul_left q low
  simp only [Nat.mul_assoc] at scale lim hi
  omega

private theorem binom_lower (b s : Nat) :
    b^(s+1)+(s+1)*b^s≤(b+1)^(s+1) := by
  induction s with
  | zero=>simp
  | succ s ih=>
    have lower:=Nat.pow_le_pow_left (Nat.le_succ b) (s+1)
    have mul:=Nat.mul_le_mul_right b ih
    have linear: b^(s+1+1)+(s+1+1)*b^(s+1)=
        (b^(s+1)+(s+1)*b^s)*b+b^(s+1) := by
      rw [Nat.pow_succ b (s+1),Nat.succ_mul (s+1),Nat.add_mul (b^(s+1)) ((s+1)*b^s) b,Nat.mul_assoc (s+1) (b^s) b,←Nat.pow_succ b s]
      simp only [Nat.succ_eq_add_one] at *
      omega
    rw [linear]
    calc _≤(b+1)^(s+1)*b+(b+1)^(s+1):=Nat.add_le_add mul lower
         _=(b+1)^(s+1+1):=by rw [Nat.pow_succ (b+1) (s+1),Nat.mul_succ ((b+1)^(s+1)) b]

private theorem precision (b k : Nat) : k*b^(k*b+1)≤(b+1)^(k*b+1) := by
  have lower:=binom_lower b (k*b)
  have mul:=Nat.mul_le_mul_right (b^(k*b)) (Nat.le_succ (k*b))
  have eq:k*b^(k*b+1)=(k*b)*b^(k*b):=by
    rw [Nat.pow_succ,Nat.mul_comm (b^(k*b)) b,Nat.mul_assoc]
  rw [eq]
  exact Nat.le_trans mul (Nat.le_trans (Nat.le_add_left _ _) lower)

theorem pairs_sparse (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (runs : thick x) (n : Nat) : sparse (pairAt (correct x) (n+1)) := by
  apply window_sparse
  intro k
  let d:=n+1
  let b:=2^d-1
  let s:=k*b+1
  obtain ⟨r,z,consec⟩:=runs (s*d)
  refine ⟨z+s*d,2^(r+s*d),b^s*2^r,Nat.two_pow_pos _,?_,?_⟩
  · have pos:=Nat.two_pow_pos d
    have bb:b+1=2^d:=by dsimp [b];omega
    have bound:=precision b k
    change k*b^s≤(b+1)^s at bound
    rw [bb] at bound
    calc k*(b^s*2^r)=(k*b^s)*2^r:=(Nat.mul_assoc _ _ _).symm
         _≤(2^d)^s*2^r:=Nat.mul_le_mul_right _ bound
         _=2^(r+s*d):=by rw [Nat.pow_add 2 r (s*d),Nat.mul_comm s d,Nat.pow_mul 2 d s,Nat.mul_comm (2^r)]
  · intro a age
    exact Rule30PulseCensus.bound x ux seed a n r z s (Nat.le_trans age (Nat.le_succ a)) consec

/-- A geometric condition on the actual singleton's dyadic records eliminates
its first-wrap corrections in upper natural density. -/
theorem corrections_sparse (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (runs : thick x) : sparse (correct x) :=
  Rule30SparsePairs.sparse_of_pairs _ (pairs_sparse x ux seed runs)

end Rule30RecordThickness
#print axioms Rule30RecordThickness.pairs_sparse
#print axioms Rule30RecordThickness.corrections_sparse

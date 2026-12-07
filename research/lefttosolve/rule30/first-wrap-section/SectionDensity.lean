prelude
import AlignedSection

namespace Rule30SectionDensity
open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)
open Rule30WrapPhase (weight total)
open Rule30AlignedSection (gate impossible)

def modulus (k : Nat) := 2^(2*k)
def census (x : Nat→Int→Bool) (k : Nat) := total (fun m=>weight (gate x m k)) (modulus k)

def unboundedObstructions : Prop := ∀k, ∃k' q, k≤k' ∧ impossible k' (q*modulus k)

theorem decay (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (obstruct : unboundedObstructions) : ∀u,∃k,2^u*census x k≤modulus k := by
  intro u
  induction u with
  | zero=>
    refine ⟨0,?_⟩
    change 1*(0+weight (gate x 0 0))≤1
    cases gate x 0 0 <;> decide
  | succ u ih=>
    obtain ⟨k,old⟩:=ih
    obtain ⟨f,q,le,bad⟩:=obstruct k
    let b:=2^(2*(f-k))
    have ratio:modulus f=b*modulus k:=by
      unfold modulus b
      rw [←Nat.pow_add,show 2*(f-k)+2*k=2*f by omega]
    have half:=Rule30AlignedSection.halves x ux seed k f (q*modulus k) q b le rfl ratio bad
    change 2*census x f≤b*census x k at half
    refine ⟨f,?_⟩
    calc 2^(u+1)*census x f=2^u*(2*census x f):=by rw [Nat.pow_succ,Nat.mul_assoc]
         _≤2^u*(b*census x k):=Nat.mul_le_mul_left _ half
         _=b*(2^u*census x k):=Nat.mul_left_comm _ _ _
         _≤b*modulus k:=Nat.mul_le_mul_left _ old
         _=modulus f:=ratio.symm

def correct (x : Nat→Int→Bool) (m : Nat) : Bool :=
  x (2*(m+1)) 0==Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*(m+1))) (2*(m+1)) 0

private theorem bounded (f : Nat→Bool) (n : Nat) : total (fun i=>weight (f i)) n≤n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    have w:weight (f n)≤1:=by cases f n <;> decide
    rw [total]
    omega

private theorem split (f : Nat→Nat) (a b : Nat) : total f (a+b)=total f a+total (fun i=>f (a+i)) b := by
  induction b with | zero=>simp [total] | succ b ih=>rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem compare (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (k N : Nat) : total (fun m=>weight (correct x m)) N≤k+total (fun m=>weight (gate x m k)) N := by
  induction N with
  | zero=>exact Nat.zero_le _
  | succ N ih=>
    by_cases little:N<k
    · have h:=bounded (correct x) (N+1)
      omega
    · have next:weight (correct x N)≤weight (gate x N k):=by
        cases c:correct x N
        · exact Nat.zero_le _
        · have yes:Agrees x (N+1):=beq_iff_eq.mp c
          rw [Rule30AlignedSection.actual_pass x ux seed N k (by omega) yes]
          exact Nat.le_refl _
      simp only [total]
      omega

private theorem periodic_bound (f : Nat→Bool) (p n : Nat) (pos:0<p) (period:∀i,f (i+p)=f i) :
    total (fun i=>weight (f i)) n≤(n/p)*total (fun i=>weight (f i)) p+p := by
  let g:=fun i=>weight (f i)
  have full (q : Nat) : total g (q*p)=q*total g p:=by
    induction q with
    | zero=>simp [total]
    | succ q ih=>
      rw [Nat.succ_mul q,Nat.succ_mul q,split,ih,Rule30AlignedLagHalving.rotate g p (fun i=>congrArg weight (period i))]
  have h:n/p*p+n%p=n:=by rw [Nat.mul_comm (n/p) p];exact Nat.div_add_mod n p
  have u:=split g (n/p*p) (n%p)
  rw [h,full] at u
  have b:=bounded (fun i=>f (n/p*p+i)) (n%p)
  have m:=Nat.mod_lt n pos
  change total g n≤(n/p)*total g p+p
  change total (fun i=>g (n/p*p+i)) (n%p)≤n%p at b
  omega

/-- Aligned forbidden lags of unbounded 2-adic valuation suffice for zero upper density of
the genuine singleton first-wrap agreements. No asymptotic property of ring centers is assumed. -/
theorem density_zero (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (obstruct : unboundedObstructions) (precision : Nat) :
    ∃start,∀N,start≤N→precision*total (fun m=>weight (correct x m)) N≤N := by
  have large (m : Nat) : m≤2^m:=by
    induction m with
    | zero=>exact Nat.zero_le _
    | succ m ih=>rw [Nat.pow_succ];have z:=Nat.two_pow_pos m;omega
  obtain ⟨k,h⟩:=decay x ux seed obstruct (2*precision)
  let p:=modulus k
  have pos:0<p:=Nat.two_pow_pos _
  have c:2*precision*census x k≤p:=Nat.le_trans (Nat.mul_le_mul_right _ (large _)) h
  refine ⟨2*precision*(k+p),?_⟩
  intro N age
  have cmp:=compare x ux seed k N
  have lim:=periodic_bound (fun m=>gate x m k) p N pos (Rule30AlignedSection.period x ux seed k)
  change total (fun m=>weight (gate x m k)) N≤(N/p)*census x k+p at lim
  have fac (a : Nat) : 2*precision*(a*census x k)≤a*p:=by
    rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ c
  have main:=Nat.le_trans (fac (N/p)) (Nat.div_mul_le_self N p)
  have est:total (fun m=>weight (correct x m)) N≤(k+p)+(N/p)*census x k:=by omega
  have scale:=Nat.mul_le_mul_left (2*precision) est
  rw [Nat.mul_add] at scale
  simp only [Nat.mul_assoc] at scale main age
  omega

end Rule30SectionDensity
#print axioms Rule30SectionDensity.decay
#print axioms Rule30SectionDensity.density_zero

prelude
import DiagonalCensus

namespace Rule30ExceptionalDensity
open Rule30PairSeparation (RuleLaw)
open Rule30DiagonalCensus (correctedHere oddRecord offsets retained freeCount)
open Rule30WrapPhase (total weight)

def corrections (N:Nat):Nat := total (fun m=>weight (correctedHere m)) N

private theorem sum_cut (f:Nat→Nat) (p n:Nat) :
    total f (p+n)=total f p+total (fun t=>f (p+t)) n := by
  induction n with
  | zero=>simp [total]
  | succ n ih=>rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem sum_le (f g:Nat→Nat) (pt:∀t,f t≤g t) (n:Nat) : total f n≤total g n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>exact Nat.add_le_add ih (pt n)

private theorem sum_mono (f:Nat→Nat) (p n:Nat) (h:p≤n) : total f p≤total f n := by
  rw [show n=p+(n-p) by omega,sum_cut];omega

private theorem sum_period_block (f:Nat→Nat) (p q:Nat) (per:∀t,f (p+t)=f t) :
    total f (q*p)=q*total f p := by
  induction q with
  | zero=>simp [total]
  | succ q ih=>
    rw [Nat.succ_mul,Nat.add_comm,sum_cut,show (fun t=>f (p+t))=f by funext t; exact per t,ih,Nat.succ_mul]
    omega

private theorem sum_unit (v:Nat→Bool) (n:Nat) : total (fun t=>weight (v t)) n≤n := by
  induction n with
  | zero=>exact Nat.le_refl 0
  | succ n ih=>
    have one:weight (v n)≤1:=by cases v n <;> decide
    rw [total];omega

/-- Every finite prefix of true diagonal exceptions is controlled explicitly by the odd return records. -/
theorem prefix_bound (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (r N:Nat) :
    corrections N ≤ 2^r+(N/2^r+1)*2^(freeCount (oddRecord x) r) := by
  let p:=2^r
  let mask:=oddRecord x
  let bit:=Rule30SingletonPhase.recordBit x (offsets x)
  let f:=fun t=>weight (retained bit mask r t)
  have positive:0<p:=Nat.two_pow_pos r
  have flip:=Rule30SingletonPhase.recordBit_complements x ux seed (offsets x) (fun _ _=>rfl)
  have period (t:Nat) : f (p+t)=f t := by
    dsimp only [f,p,bit,mask]
    rw [Nat.add_comm,Rule30DiagonalCensus.retained_period _ flip]
  have mass:total f p=2^freeCount mask r:=Rule30DiagonalCensus.record_census _ flip _ _
  by_cases short:N≤p
  · have u:=sum_unit correctedHere N
    change total _ N≤p+_
    omega
  · let d:=N-p
    have window (t:Nat):weight (correctedHere (p+t))≤f t := by
      cases color:correctedHere (p+t)
      · exact Nat.zero_le _
      · have h:=Rule30DiagonalCensus.diagonal_passes x ux seed r (p+t) (by change p≤p+t;omega) color
        have shifted:f (p+t)=1:=by change weight _=1; rw [h];rfl
        rw [period t] at shifted
        change 1≤f t;omega
    have left:=sum_unit correctedHere p
    have right:=sum_le _ _ window d
    have cover:d≤(N/p+1)*p:=by
      have exact_:=Nat.mod_add_div N p
      have rem:=Nat.mod_lt N positive
      rw [Nat.mul_comm p (N/p)] at exact_
      rw [Nat.add_mul,Nat.one_mul]
      dsimp only [d]
      omega
    have comparison:=sum_mono f _ _ cover
    rw [sum_period_block _ _ _ period,mass] at comparison
    change total _ N ≤ p+(N/p+1)*2^freeCount mask r
    have splitN:N=p+d:=by dsimp only [d];omega
    conv => lhs;rw [splitN,sum_cut]
    omega

/-- A finite-rank criterion with an explicit horizon for any desired integer precision. -/
theorem precision_from_rank (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (r k N:Nat)
    (thin:2*k*2^(freeCount (oddRecord x) r)≤2^r)
    (horizon:2*k*(2^r+2^(freeCount (oddRecord x) r))≤N) : k*corrections N≤N := by
  let p:=2^r
  let c:=2^freeCount (oddRecord x) r
  let q:=N/p
  have bound:corrections N≤p+(q+1)*c:=prefix_bound x ux seed r N
  have mult:=Nat.mul_le_mul_left (2*k) bound
  have exact_:q*p≤N:=Nat.div_mul_le_self N p
  have small:=Nat.mul_le_mul_left q thin
  change q*(2*k*c)≤q*p at small
  change 2*k*(p+c)≤N at horizon
  have id:2*k*(p+(q+1)*c)=2*k*(p+c)+q*(2*k*c) := by
    rw [Nat.add_mul,Nat.one_mul,show p+(q*c+c)=p+c+q*c by omega,Nat.mul_add,
      ←Nat.mul_assoc (2*k),Nat.mul_comm (2*k) q,Nat.mul_assoc q (2*k) c]
  rw [id] at mult
  rw [Nat.mul_assoc] at mult
  omega

def tested (mask:Nat→Bool) : Nat→Nat
  | 0=>0
  | r+1=>tested mask r+(if mask r then 1 else 0)

private theorem count_split (mask:Nat→Bool) (r:Nat) : freeCount mask r+tested mask r=r := by
  induction r with
  | zero=>rfl
  | succ r ih=>cases h:mask r <;> simp [freeCount,tested,h] <;> omega

/-- Infinitely many odd record sites imply zero density of the genuine first-wrap corrections. -/
theorem sparse_of_unbounded_odd (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0))
    (many:∀j:Nat,∃r:Nat,j≤tested (oddRecord x) r) :
    ∀k:Nat,∃N₀:Nat,∀N:Nat,N₀≤N → k*corrections N≤N := by
  intro k
  obtain ⟨r,hr⟩:=many (2*k)
  let f:=freeCount (oddRecord x) r
  let d:=tested (oddRecord x) r
  have power : d≤2^d:=by
    induction d with
    | zero=>decide
    | succ d ih=>rw [Nat.pow_succ]; have one:=Nat.two_pow_pos d;omega
  have total_:d+f=r:=by have a:=count_split (oddRecord x) r;dsimp only [d,f];omega
  have thin:2*k*2^f≤2^r:=by
    rw [←total_,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hr power)
  exact ⟨_,fun N h=>precision_from_rank x ux seed r k N thin h⟩

end Rule30ExceptionalDensity
#print axioms Rule30ExceptionalDensity.prefix_bound
#print axioms Rule30ExceptionalDensity.precision_from_rank
#print axioms Rule30ExceptionalDensity.sparse_of_unbounded_odd

prelude
import SingletonPhaseCoordinates

namespace Rule30DiagonalCensus
open Rule30PairSeparation (RuleLaw)
open Rule30DyadicCoordinates (record)
open Rule30RecordSampling (Complements)
open Rule30SingletonPhase (recordBit recordBit_complements)
open Rule30WrapPhase (weight total)

def retained (bit : Nat → Nat → Bool) (screen:Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | r+1, t => retained bit screen r t && (!(screen r) || !(bit r t))

def freeCount (screen:Nat → Bool) : Nat → Nat
  | 0 => 0
  | r+1 => freeCount screen r + (if screen r then 0 else 1)

private theorem double_pow (r : Nat) : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ];omega

theorem retained_period (bit:Nat → Nat → Bool) (flip:Complements bit) (mask:Nat → Bool)
    (r t:Nat) : retained bit mask r (t+2^r)=retained bit mask r t := by
  induction r generalizing t with
  | zero=>rfl
  | succ r ih=>
    rw [double_pow,show t+(2^r+2^r)=(t+2^r)+2^r by omega]
    simp only [retained,ih,flip r (t+2^r),flip r t,Bool.not_not]

private theorem sum_split (f:Nat→Nat) (p n:Nat) :
    total f (p+n)=total f p+total (fun t=>f (p+t)) n := by
  induction n with
  | zero=>simp [total]
  | succ n ih=>rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem total_le (f g:Nat→Nat) (pt:∀t,t<n→f t≤g t) : total f n≤total g n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>exact Nat.add_le_add (ih (fun t h=>pt t (by omega))) (pt n (by omega))

/-- Exact number of phase patterns remaining when designated record bits must be zero. -/
theorem record_census (bit:Nat → Nat → Bool) (flip:Complements bit)
    (mask:Nat → Bool) (r:Nat) :
    total (fun t=>weight (retained bit mask r t)) (2^r)=2^freeCount mask r := by
  induction r with
  | zero=>rfl
  | succ r ih=>
    cases choice:mask r
    · have copies (t:Nat): retained bit mask r (2^r+t)=retained bit mask r t := by
        rw [Nat.add_comm,retained_period bit flip]
      simp only [retained,choice,Bool.not_false,Bool.true_or,Bool.and_true,freeCount,
        Nat.add_one,double_pow,sum_split,copies,ih]
      exact (double_pow _).symm
    · have paired:=Rule30WrapPhase.paired_count (2^r) 0 (retained bit mask r) (bit r)
        (retained_period bit flip mask r) (flip r)
      rw [double_pow]
      simpa only [retained,choice,Bool.not_true,Bool.false_or,Nat.add_zero,freeCount,reduceIte,ih] using paired

def oddRecord (x:Nat → Int → Bool) (j:Nat) : Bool :=
  decide (record x (2^j)%2=1)

def offsets (x:Nat → Int → Bool) (r _:Nat) : Nat := record x (2^r)/2

def correctedHere (m:Nat):Bool := Rule30FirstWrap.clearRay (2*m)

private theorem bound_record (x:Nat → Int → Bool) (p:Nat) : record x p≤2*p := by
  unfold record
  induction 2*p with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [Rule30DyadicCoordinates.first];split
    · omega
    · exact Nat.le_refl _

theorem diagonal_passes (x:Nat → Int → Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (r m:Nat) (age:2^r≤m) (yes:correctedHere m=true) :
    retained (recordBit x (offsets x)) (oddRecord x) r m=true := by
  induction r with
  | zero=>rfl
  | succ r ih=>
    have inc:=Nat.two_pow_pos r
    have dbl:=double_pow r
    have old:=ih (by omega)
    rw [retained,old,Bool.true_and]
    by_cases chosen:oddRecord x r=true
    · rw [chosen,Bool.not_true,Bool.false_or]
      have corrected:Rule30FirstWrap.clearRay (2*m)=true:=yes
      have eq: x (2*m) 0=Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*m)) (2*m) 0 :=
        (Rule30FirstWrap.finite_ring_criterion x ux seed (2*m) (by omega)).mpr
          ((Rule30FirstWrap.clearRay_iff _).mp corrected)
      have tests:=(Rule30FirstWrap.even_character x ux seed m (by omega)).mp eq
      let e:=record x (2^r)
      have odd:e%2=1:=of_decide_eq_true chosen
      have hb:e≤2*2^r:=bound_record x _
      have white:=tests (e/2) (by omega)
      change (!Rule30FirstWrap.front x (e:Int) (m+e/2))=true
      rw [show e=2*(e/2)+1 by omega] at white ⊢
      simpa only [show (2*(e/2)+1)/2=e/2 by omega,Bool.not_false] using congrArg Bool.not white
    · cases value:oddRecord x r
      · rfl
      · exact False.elim (chosen value)

/-- A direct finite bound on true first-wrap corrections in the half-size interval [2^r,2^(r+1)).
Every odd dyadic record observed so far halves the upper bound, even though the test depth is m itself. -/
theorem singleton_diagonal_census (x:Nat → Int → Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (r:Nat) :
    total (fun t=>weight (correctedHere (2^r+t))) (2^r) ≤ 2^(freeCount (oddRecord x) r) := by
  let bit:=recordBit x (offsets x)
  let mask:=oddRecord x
  have flip:Complements bit:=recordBit_complements x ux seed _ (fun _ _=>rfl)
  rw [←record_census bit flip mask r]
  apply total_le
  intro t _
  cases y:correctedHere (2^r+t)
  · exact Nat.zero_le _
  · have h:=diagonal_passes x ux seed r (2^r+t) (by omega) y
    rw [show 2^r+t=t+2^r by omega,retained_period bit flip mask] at h
    change 1≤weight (retained bit mask r t)
    rw [h];exact Nat.le_refl _

end Rule30DiagonalCensus
#print axioms Rule30DiagonalCensus.record_census
#print axioms Rule30DiagonalCensus.diagonal_passes
#print axioms Rule30DiagonalCensus.singleton_diagonal_census

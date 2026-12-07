prelude
import PairedRecords
import AdaptiveCensus

namespace Rule30PairCensus
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front)
open Rule30DyadicCoordinates (record record_flip)
open Rule30PairedRecords (active charge Agrees)
open Rule30AdaptiveCensus (Law high stake observations)
open Rule30WrapPhase (total)

def enabled (x : Nat → Int → Bool) (d r m : Nat) : Bool :=
  let e:=record x (2^r)
  if e%2=1 then true else active x e m d

def gate (x : Nat → Int → Bool) (d r m : Nat) : Bool :=
  let e:=record x (2^r)
  if e%2=1 then front x e (m+e/2) else charge x e m d

theorem phase_law (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (d : Nat) : Law (enabled x d) (gate x d) := by
  intro r m
  let e:=record x (2^r)
  have pos:=Nat.two_pow_pos r
  by_cases odd:e%2=1
  · simp only [enabled,gate,show record x (2^r)%2=1 from odd,if_true]
    rw [show m+2^r+record x (2^r)/2=(m+record x (2^r)/2)+2^r by omega,record_flip x ux seed (2^r) pos]
    cases front x (record x (2^r)) (m+record x (2^r)/2) <;> decide
  · simp only [enabled,gate,show ¬record x (2^r)%2=1 from odd,if_false]
    exact ⟨Rule30PairedRecords.active_old_phase x ux seed (2^r) m d,
      Rule30PairedRecords.charge_lift x ux seed (2^r) m d pos⟩

private theorem first_le (test : Nat→Bool) (n : Nat) : Rule30DyadicCoordinates.first test n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih=>rw [Rule30DyadicCoordinates.first];split <;> omega

private theorem zero_at_pair (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (d r m : Nat) (age : 2^r<m)
    (l : Agrees x m) (h : Agrees x (m+d)) : gate x d r m=false := by
  let e:=record x (2^r)
  have before:e≤2*2^r:=first_le _ _
  have lt:e/2<m:=by omega
  by_cases odd:e%2=1
  · have src:=((Rule30FirstWrap.even_character x ux seed m (by omega)).mp l) (e/2) lt
    have eq:((2*(e/2)+1:Nat):Int)=e:=by omega
    rw [eq] at src
    simpa only [gate,show record x (2^r)%2=1 from odd,if_true] using src
  · simpa only [gate,show ¬record x (2^r)%2=1 from odd,if_false] using
      (Rule30PairedRecords.pair_forces_zero x ux seed e m d (by omega) lt l h)

/-- Each actual pair in this block pays two for every observed active preceding rank. -/
theorem pair_weight (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (d r m : Nat) (age : 2^r≤m)
    (l : Agrees x m) (h : Agrees x (m+d)) :
    stake (enabled x d) (gate x d) r m=2^observations (enabled x d) r m := by
  apply Rule30AdaptiveCensus.value_of_passes
  intro j hj _
  have p:2^j<2^r:=Nat.pow_lt_pow_right (by decide:1<2) hj
  exact zero_at_pair x ux seed d j m (by omega) l h

/-- The finite certificate for true pairs can count active even records as well as odd ones. -/
theorem pair_in_census (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (d r k t : Nat)
    (activeCount : k≤observations (enabled x d) r (2^r+t))
    (l : Agrees x (2^r+t)) (h : Agrees x (2^r+t+d)) :
    high (enabled x d) (gate x d) r k t=1 := by
  have w:=pair_weight x ux seed d r (2^r+t) (by omega) l h
  rw [Nat.add_comm (2^r) t,Rule30AdaptiveCensus.periodic _ _ (phase_law x ux seed d)] at w
  unfold high
  apply if_pos
  rw [w]
  rw [Nat.add_comm t (2^r)]
  exact Nat.pow_le_pow_right (by decide:0<2) activeCount

/-- The total number of certified candidate residues is bounded at every fixed lag and precision. -/
theorem candidate_bound (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (d r k : Nat) :
    2^k*total (high (enabled x d) (gate x d) r k) (2^r)≤2^r :=
  Rule30AdaptiveCensus.tail_bound _ _ (phase_law x ux seed d) _ _

end Rule30PairCensus
#print axioms Rule30PairCensus.phase_law
#print axioms Rule30PairCensus.pair_weight
#print axioms Rule30PairCensus.pair_in_census
#print axioms Rule30PairCensus.candidate_bound

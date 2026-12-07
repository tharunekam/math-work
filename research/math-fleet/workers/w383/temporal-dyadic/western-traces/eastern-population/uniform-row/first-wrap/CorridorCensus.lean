prelude
import EightColumnCorridor
import WordCensus

namespace Rule30CorridorCensus
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front)
open Rule30DyadicCoordinates (record record_flip)
open Rule30RecordSampling (Complements readings)
open Rule30WordCensus (blockProd cap capacity)
open Rule30PairedRecords (Agrees)
open Rule30WrapPhase (total)

def site (x : Nat→Int→Bool) (j : Nat) := record x (2^j)
def delay (e : Nat) := if e%2=1 then e/2 else 3+e/2

def observed (x : Nat→Int→Bool) (j m : Nat) := front x (site x j:Int) (m+delay (site x j))

theorem flips (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0)) :
    Complements (observed x) := by
  intro j m
  unfold observed
  rw [show m+2^j+delay (site x j) = (m+delay (site x j))+2^j by omega]
  exact record_flip x ux seed _ (Nat.two_pow_pos _) _

def allow (e f : Nat) (a b : Bool) : Nat :=
  if (e%2=1 ∧ a=true) ∨ (f%2=1 ∧ b=true) ∨ (¬e%2=1 ∧ f=e+2 ∧ a=true ∧ b=true) then 0 else 1

/-- A start rank of zero or one lets either alignment of consecutive dyadic levels be examined. -/
def mask (x : Nat→Int→Bool) (s q : Nat) := allow (site x (s+2*q)) (site x (s+2*q+1))

/-- With two adjacent even sites, the local factor is three rather than four. -/
theorem factor (e f : Nat) :
    ((allow e f false false+allow e f false true)+(allow e f true false+allow e f true true))=
    if e%2=1 ∧ f%2=1 then 1 else if e%2=1 ∨ f%2=1 then 2 else if f=e+2 then 3 else 4 := by
  by_cases he:e%2=1 <;> by_cases hf:f%2=1 <;> by_cases eq:f=e+2 <;>
    simp [allow,he,hf,eq] <;> omega

private theorem first_le (g : Nat→Bool) (n : Nat) : Rule30DyadicCoordinates.first g n≤n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>rw [Rule30DyadicCoordinates.first];split <;> omega

private theorem site_le (x : Nat→Int→Bool) (j : Nat) : site x j≤2*2^j:=first_le _ _

private theorem odd_zero (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (j m : Nat) (odd : site x j%2=1) (age : site x j/2<m) (l : Agrees x m) : observed x j m=false := by
  have hit:=((Rule30FirstWrap.even_character x ux seed m (by omega)).mp l) (site x j/2) age
  rw [show ((2*(site x j/2)+1:Nat):Int)=(site x j:Int) by omega] at hit
  simpa only [observed,delay,odd,if_true] using hit

theorem allow_pair (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (j m : Nat) (age : 2^(j+1)+3≤m) (l : Agrees x m) (r : Agrees x (m+4)) :
    allow (site x j) (site x (j+1)) (observed x j m) (observed x (j+1) m)=1 := by
  have eBound:=site_le x j
  have fBound:=site_le x (j+1)
  have larger:2^j≤2^(j+1):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
  unfold allow
  apply if_neg
  intro fail
  rcases fail with ⟨odd,y⟩|⟨odd,y⟩|⟨even,adj,a,b⟩
  · exact Bool.noConfusion (y.symm.trans (odd_zero x ux seed j m odd (by omega) l))
  · exact Bool.noConfusion (y.symm.trans (odd_zero x ux seed (j+1) m odd (by omega) l))
  · let i:=site x j/2
    have firstSite:(site x j:Int)=((2*i:Nat):Int):=by dsimp [i];omega
    have nextSite:(site x (j+1):Int)=((2*(i+1):Nat):Int):=by dsimp [i];omega
    have sta : delay (site x j)=3+i := by simp only [delay,show site x j%2≠1 by omega,if_false,i]
    have stb : delay (site x (j+1))=3+(i+1) := by
      unfold delay
      rw [if_neg (by omega)]
      dsimp [i];omega
    simp only [observed,sta,firstSite,show m+(3+i)=m+3+i by omega] at a
    simp only [observed,stb,nextSite,show m+(3+(i+1))=m+3+(i+1) by omega] at b
    have no:=Rule30EightColumnCorridor.even_record_pair x ux seed m i (by dsimp [i];omega) l r a
    exact Bool.noConfusion (b.symm.trans no)

private theorem pass0 (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (u m : Nat) (age : 2^(2*u)+3≤m) (l : Agrees x m) (r : Agrees x (m+4)) :
    blockProd (mask x 0) u (readings (observed x) (2*u) m)=1 := by
  induction u with
  | zero=>rfl
  | succ u ih=>
    change blockProd (mask x 0) u (readings (observed x) (2*u) m)*
      mask x 0 u (observed x (2*u) m) (observed x (2*u+1) m)=1
    have pow0:2^(2*u)≤2^(2*(u+1)):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    have pow1:2^(2*u+1)≤2^(2*(u+1)):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    rw [ih (by omega)]
    simp only [mask,Nat.zero_add]
    rw [allow_pair x ux seed (2*u) m (by omega) l r]

private theorem shifted (bit : Nat→Nat→Bool) (u a t : Nat) :
    readings (fun j v=>bit j (a+v)) u t=readings bit u (a+t) := by
  induction u with
  | zero=>rfl
  | succ u ih=>simp only [readings,ih];rfl

private theorem total_le (f g : Nat→Nat) (n : Nat) (h : ∀t,t<n→f t≤g t) : total f n≤total g n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>rw [total,total];exact Nat.add_le_add (ih (fun t ht=>h t (by omega))) (h n (by omega))

def paired (x : Nat→Int→Bool) (m : Nat) : Nat :=
  if (x (2*m) 0==Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*m)) (2*m) 0) &&
    (x (2*(m+4)) 0==Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*(m+4))) (2*(m+4)) 0)
  then 1 else 0

/-- Exact dyadic product certificate for actual pairs at half-size distance four. -/
theorem actual_count (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (u a : Nat) (age : 2^(2*u)+3≤a) :
    total (fun t=>paired x (a+t)) (2^(2*u))≤capacity (mask x 0) u := by
  let bit:=fun j t=>observed x j (a+t)
  have law : Complements bit:=by
    intro j t
    change observed x j (a+(t+2^j))= !observed x j (a+t)
    rw [←Nat.add_assoc,flips x ux seed j]
  rw [←Rule30WordCensus.block_census bit law]
  apply total_le
  intro t _
  unfold paired
  split
  next yes=>
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    have p:=pass0 x ux seed u (a+t) (by omega) yes.1 yes.2
    change 1≤blockProd _ u (readings (fun j v=>observed x j (a+v)) (2*u) t)
    rw [shifted,p]
    exact Nat.le_refl _
  next no=>exact Nat.zero_le _

end Rule30CorridorCensus
#print axioms Rule30CorridorCensus.flips
#print axioms Rule30CorridorCensus.factor
#print axioms Rule30CorridorCensus.allow_pair
#print axioms Rule30CorridorCensus.actual_count

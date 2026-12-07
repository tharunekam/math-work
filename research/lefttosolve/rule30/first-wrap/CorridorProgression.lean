prelude
import CorridorCensus

namespace Rule30CorridorProgression
open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)
open Rule30RecordSampling (Complements readings)
open Rule30CorridorCensus (allow mask observed site flips paired)
open Rule30WordCensus (capacity blockProd)
open Rule30WrapPhase (total)

/-- Sampling a fixed residue class at spacing 2^s exposes the remaining record coordinates. -/
theorem successive (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (s a : Nat) : Complements (fun j t=>observed x (s+j) (a+2^s*t)) := by
  intro j t
  change observed x (s+j) (a+2^s*(t+2^j))= !observed x (s+j) (a+2^s*t)
  rw [Nat.mul_add,←Nat.pow_add,←Nat.add_assoc]
  exact flips x ux seed _ _

private theorem accepted (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (s a u t : Nat) (age : 2^(s+2*u)+3≤a) (l : Agrees x (a+2^s*t)) (r : Agrees x (a+2^s*t+4)) :
    blockProd (mask x s) u (readings (fun j t=>observed x (s+j) (a+2^s*t)) (2*u) t)=1 := by
  induction u with
  | zero=>rfl
  | succ u ih=>
    let m:=a+2^s*t
    change blockProd (mask x s) u (readings _ (2*u) t)*
      mask x s u (observed x (s+2*u) m) (observed x (s+(2*u+1)) m)=1
    have po:2^(s+2*u)≤2^(s+2*(u+1)):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    have pn:2^(s+2*u+1)≤2^(s+2*(u+1)):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    rw [ih (by omega)]
    simp only [mask,←Nat.add_assoc s (2*u) 1]
    rw [Rule30CorridorCensus.allow_pair x ux seed (s+2*u) m (by dsimp [m];omega) l r]

private theorem total_le (f g : Nat→Nat) (n : Nat) (h : ∀t,t<n→f t≤g t) : total f n≤total g n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>rw [total,total];exact Nat.add_le_add (ih (fun t ht=>h t (by omega))) (h n (by omega))

/-- Every residue class of starts with stride 2^s has the bound at the same rank alignment. -/
theorem count (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (s a u : Nat) (age : 2^(s+2*u)+3≤a) :
    total (fun t=>paired x (a+2^s*t)) (2^(2*u))≤capacity (mask x s) u := by
  rw [←Rule30WordCensus.block_census _ (successive x ux seed s a)]
  apply total_le; intro t _
  unfold paired
  split
  next yes=>
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    rw [accepted x ux seed s a u t age yes.1 yes.2]
    exact Nat.le_refl _
  next no=>exact Nat.zero_le _

end Rule30CorridorProgression
#print axioms Rule30CorridorProgression.successive
#print axioms Rule30CorridorProgression.count

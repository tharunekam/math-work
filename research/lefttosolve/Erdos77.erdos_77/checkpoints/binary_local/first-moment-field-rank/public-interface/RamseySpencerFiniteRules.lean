module
prelude
public import RamseyAlterationFinite
public import Init.Data.Fin.Iterate
public import Init.Omega

@[expose] public section

namespace Erdos77RamseyEntropy

/-- Finite correction to the cutoff t<k/2 for Spencer's certificate.
Division and subtraction in this definition have type Nat. -/
def spencerOffset (k : Nat) : Nat :=
  if k=4 ∨ k=6 then 2 else
    if (k%2=0 ∧ k≤244) ∨ (k%2=1 ∧ k≤15) then 1 else 0

def spencerFirstBad (k : Nat) : Nat := k/2-spencerOffset k

theorem spencer_first_bad_large (k : Nat) (large : 248≤k) : spencerFirstBad k=k/2 := by
  unfold spencerFirstBad spencerOffset
  rw [if_neg (show ¬(k=4 ∨ k=6) by omega),
      if_neg (show ¬((k%2=0 ∧ k≤244) ∨ (k%2=1 ∧ k≤15)) by omega),Nat.sub_zero]

def spencerLoad (k t : Nat) : Nat :=
  2*(binomialViaFalling k 2*binomialViaFalling (k*2^t) (k-2)+1)

def spencerCapacity (k : Nat) : Nat := 2^(binomialViaFalling k 2)

/-- The two rational bounds 2.7 < exp(1) < 2.75 suffice at the last
admissible and the first inadmissible dyadic orders. -/
def spencerFiniteCert (k : Nat) : Bool := decide (
  (spencerFirstBad k=0 ∨ 11*spencerLoad k (spencerFirstBad k-1)≤4*spencerCapacity k) ∧
  10*spencerCapacity k<27*spencerLoad k (spencerFirstBad k))

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencerFiniteCert

#print axioms Erdos77RamseyEntropy.spencer_first_bad_large

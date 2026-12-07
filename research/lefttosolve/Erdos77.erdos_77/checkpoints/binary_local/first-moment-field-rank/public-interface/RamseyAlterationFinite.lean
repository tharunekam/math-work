module
prelude
public import RamseyFactorialGap
public import Init.Data.Fin.Iterate
public import Init.Omega

@[expose] public section

namespace Erdos77RamseyEntropy

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (n-j)*falling n j

def binomialViaFalling (n k : Nat) : Nat := falling n k/factorial k

/-- Verify every small index in the integer alteration budget against
falling factorials, including equality in the three-vertex case. -/
theorem alteration_small (t k : Nat) (hk : k<13) (scale : 2*t+3≤k) :
    2*binomialViaFalling ((k+1)*2^t) k≤2^t*2^(binomialViaFalling k 2) := by
  have all : ∀ (a : Fin 13) (b : Fin 5), 2*b.val+3≤a.val →
      2*binomialViaFalling ((a.val+1)*2^b.val) a.val≤2^b.val*2^(binomialViaFalling a.val 2) := by
    decide +kernel
  exact all ⟨k,hk⟩ ⟨t,by omega⟩ scale

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.alteration_small

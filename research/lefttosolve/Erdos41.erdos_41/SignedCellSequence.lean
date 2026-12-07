module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.SignedCellSequence

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

/-- Sum a signed endpoint lower bound over a contiguous finite range.
The two endpoint components cancel exactly without truncated subtraction. -/
theorem accumulate (P Q G : Nat → Nat) (n : Nat)
    (step : ∀j,j<n → P j+Q (j+1)≤P (j+1)+Q j+G j) :
    P 0+Q n≤P n+Q 0+total G n := by
  induction n with
  | zero => simp [total,Nat.add_comm]
  | succ n ih =>
    have before := ih (fun j hj => step j (by omega))
    have one := step n (by omega)
    rw [total]
    omega

end Erdos41.SignedCellSequence
#print axioms Erdos41.SignedCellSequence.accumulate

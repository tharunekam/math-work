module
prelude
public import WitegBalance

public section
namespace WitegBalance
open WitegForest

abbrev forced : List Nat := [3,5,7,19,31,223,607]

/-- Cancelling the seven fixed ordinary prime factors from the unitary
identity gives exactly the target 4196191/4194304 used by the forest.
The three positive quantities are the actual binary and repeated odd
prime powers. No cutoff or upper bound replaces any true exponent. -/
theorem initial_of_unitary_kernel {pending : List Nat} {u v w : Nat}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (pos : ∀ p ∈ pending, 0 < p)
    (kernel : ((u+1)*(v+1)*(w+1)) * ((pending.map Nat.succ).prod*(forced.map Nat.succ).prod)
      = (2*(u*v*w))*(pending.prod*forced.prod)) :
    Balanced Fraction.one pending ((u+1)*(v+1)*(w+1)) (u*v*w) 4196191 4194304 := by
  apply initial (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
    (Nat.mul_pos (Nat.mul_pos hu hv) hw) (by decide) pos
  let g := 2*3*5*7*19
  have up : (forced.map Nat.succ).prod = g*4194304 := by decide
  have down : 2*forced.prod = g*4196191 := by decide
  apply Nat.eq_of_mul_eq_mul_left (show 0 < g by decide)
  calc
    _ = ((u+1)*(v+1)*(w+1)) * ((pending.map Nat.succ).prod*(forced.map Nat.succ).prod) := by
      change g * ((pending.map Nat.succ).prod * ((u+1)*(v+1)*(w+1)) * 4194304) = _
      rw [up]; ac_rfl
    _ = (2*(u*v*w))*(pending.prod*forced.prod) := kernel
    _ = (u*v*w)*pending.prod*(2*forced.prod) := by ac_rfl
    _ = _ := by rw [down]; ac_rfl

#print axioms initial_of_unitary_kernel
end WitegBalance

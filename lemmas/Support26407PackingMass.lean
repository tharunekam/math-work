prelude
import Force8191Euler
import SupportContinuationMass

/-! Cleared residual mass bounds for an actual 26407 support partition. -/
namespace Support26407PackingMass
open Force8191Euler

def L : Nat := 10^18

def exceptionalFloor : Nat := 2^64

private theorem perm_prod {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (a * ·) ih
  | swap a b xs => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- A common denominator can vary between certificates. The scale cancels
after charging every remaining ordinary prime. -/
theorem cap {scale D U : Nat} (hD : 0 < D) (outside : List Nat) (cost : Nat → Nat)
    (cover : ∀ p ∈ outside, scale * D ≤ p * cost p)
    (total : mass cost outside ≤ U * D) :
    (scale - U) * eulerNum outside ≤ scale * outside.prod := by
  have bound := product_bound outside (scale * D) cost cover
  have gap : (scale - U) * D ≤ scale * D - mass cost outside := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_left total _
  apply Nat.le_of_mul_le_mul_left (c := D) _ hD
  calc
    _ = ((scale - U) * D) * eulerNum outside := by ac_rfl
    _ ≤ (scale * D - mass cost outside) * eulerNum outside := Nat.mul_le_mul_right _ gap
    _ ≤ (scale * D) * outside.prod := bound
    _ = _ := by ac_rfl

private theorem exceptional {a u v : Nat} (hu : a ≤ u) (hv : a ≤ v) :
    (u+1)*(v+1)*(a*a) ≤ ((a+1)*(a+1))*(u*v) := by
  have one (x : Nat) (hx : a ≤ x) : (x+1)*a ≤ (a+1)*x := by
    rw [Nat.add_one_mul, Nat.add_one_mul, Nat.mul_comm x a]
    exact Nat.add_le_add_left hx _
  calc
    _ = ((u+1)*a)*((v+1)*a) := by ac_rfl
    _ ≤ ((a+1)*u)*((a+1)*v) := Nat.mul_le_mul (one u hu) (one v hv)
    _ = _ := by ac_rfl

/-- If the exact known Euler product and the two exceptional factors still
fall short after the residual cap, the assumed physical support is impossible. -/
theorem exclude {u v U D : Nat} (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (V K outside : List Nat) (positive : ∀ p ∈ V, 0 < p)
    (partition : V.Perm (K ++ outside)) (hD : 0 < D) (cost : Nat → Nat)
    (cover : ∀ p ∈ outside, L * D ≤ p * cost p)
    (total : mass cost outside ≤ U * D)
    (short : eulerNum K * ((exceptionalFloor+1)*(exceptionalFloor+1)) * L <
      (2 * K.prod * (exceptionalFloor*exceptionalFloor)) * (L-U))
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) : False := by
  have hFloor : 0 < exceptionalFloor := by decide +kernel
  have exPos := Nat.mul_pos (Nat.lt_of_lt_of_le hFloor hu) (Nat.lt_of_lt_of_le hFloor hv)
  have tailPos : 0 < outside.prod := List.prod_pos_iff_forall_pos_nat.mpr
    (fun p hp => positive p (partition.mem_iff.mpr (List.mem_append_right _ hp)))
  have dp : V.prod = K.prod * outside.prod := (perm_prod partition).trans List.prod_append
  have np : eulerNum V = eulerNum K * eulerNum outside := by
    simpa only [eulerNum, List.map_append, List.prod_append] using
      (perm_prod (partition.map (fun p => p+1)))
  have exactBalance : eulerNum K * ((u+1)*(v+1)) * eulerNum outside =
      2 * K.prod * (u*v) * outside.prod := by
    rw [np, dp] at balance
    calc
      _ = (u+1)*(v+1)*(eulerNum K*eulerNum outside) := by ac_rfl
      _ = 2*u*v*(K.prod*outside.prod) := balance
      _ = _ := by ac_rfl
  exact Erdos1052.SupportContinuationMass.exclude tailPos exPos (cap hD outside cost cover total)
    (exceptional hu hv) short exactBalance

#print axioms cap
#print axioms exclude
end Support26407PackingMass

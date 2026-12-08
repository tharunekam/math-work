prelude
import Force8191Euler

/-! A cutoff for each prime outside an actual balanced core. -/
namespace Support26407PackingFloor
open Force8191Euler

private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons p _ ih => exact congrArg (p * ·) ih
  | swap a b tail => simp [Nat.mul_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem prod_le_num (xs : List Nat) : xs.prod ≤ eulerNum xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p t ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

/-- Strictness comes from the two exceptional factors even when no
ordinary factor outside the displayed core remains. -/
theorem strict_core {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (V K rest : List Nat) (pos : ∀ p ∈ V, 0 < p) (part : V.Perm (K ++ rest))
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) :
    eulerNum K < 2*K.prod := by
  have posK : 0 < eulerNum K := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    exact Nat.zero_lt_succ _)
  have posR : 0 < rest.prod := List.prod_pos_iff_forall_pos_nat.mpr
    (fun p hp => pos p (part.mem_iff.mpr (List.mem_append_right _ hp)))
  have dp := (prod_perm part).trans List.prod_append
  have np : eulerNum V = eulerNum K*eulerNum rest := by
    simpa only [eulerNum, List.map_append, List.prod_append] using
      (prod_perm (part.map (fun p => p+1)))
  rw [np,dp] at balance
  have ex : u*v < (u+1)*(v+1) := by
    rw [Nat.mul_add_one,Nat.add_one_mul]
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := u*v*rest.prod)
  calc
    _ = (u*v)*(eulerNum K*rest.prod) := by ac_rfl
    _ < ((u+1)*(v+1))*(eulerNum K*rest.prod) :=
      Nat.mul_lt_mul_of_pos_right ex (Nat.mul_pos posK posR)
    _ ≤ ((u+1)*(v+1))*(eulerNum K*eulerNum rest) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prod_le_num _))
    _ = 2*u*v*(K.prod*rest.prod) := balance
    _ = _ := by ac_rfl

/-- This is the floor used in the finite row search, with its strict endpoint. -/
theorem outside_gt_floor {u v p : Nat} (hu : 0 < u) (hv : 0 < v)
    (V K outside : List Nat) (pos : ∀ q ∈ V, 0 < q) (part : V.Perm (K ++ outside))
    (hp : p ∈ outside) (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) :
    eulerNum K / (2*K.prod-eulerNum K) < p := by
  have coreBound := strict_core hu hv V K outside pos part balance
  have rest : V.Perm ((K ++ [p]) ++ outside.erase p) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      part.trans ((List.perm_cons_erase hp).append_left K)
  have bound := strict_core hu hv V (K++[p]) (outside.erase p) pos rest balance
  have calcBound : eulerNum K*p + eulerNum K < 2*K.prod*p := by
    simpa [eulerNum, List.map_append, List.prod_append, Nat.mul_add_one, Nat.mul_assoc] using bound
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt coreBound)).mpr
  rw [Nat.mul_comm p, Nat.sub_mul]
  omega

#print axioms strict_core
#print axioms outside_gt_floor
end Support26407PackingFloor

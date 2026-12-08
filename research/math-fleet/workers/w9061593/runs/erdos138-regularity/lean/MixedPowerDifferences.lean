import Mathlib

/-! # Exact top and penultimate mixed forward differences of powers -/
namespace OMA.MixedPowerDifferences
open Finset
open scoped BigOperators

variable {R : Type*} [CommRing R]

def shiftDiff (d : R) : (R → R) →ₗ[R] (R → R) where
  toFun f := fun x => f (x+d)-f x
  map_add' f g := by funext x; simp; ring
  map_smul' c f := by funext x; simp [mul_sub]

noncomputable def differences : List R → (R → R) →ₗ[R] (R → R)
  | [] => LinearMap.id
  | d :: ds => (differences ds).comp (shiftDiff d)

private theorem shift_pow (d : R) (n : ℕ) :
    shiftDiff d (fun x : R => x^(n+1)) =
      ∑ j ∈ range (n+1), (((n+1).choose j : R)*d^(n+1-j)) • (fun x : R => x^j) := by
  classical
  funext x
  change (x+d)^(n+1)-x^(n+1) = _
  rw [add_pow, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    add_sub_cancel_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  ring

private theorem diff_lower_top (ds : List R) :
    (∀ j : ℕ, j < ds.length → differences ds (fun x : R => x^j) = 0) ∧
      differences ds (fun x : R => x^ds.length) =
        fun _ => (ds.length.factorial : R)*ds.prod := by
  classical
  induction ds with
  | nil =>
      constructor
      · intro j hj
        simp at hj
      · funext x
        simp [differences]
  | cons d ds ih =>
      obtain ⟨low, top⟩ := ih
      constructor
      · intro j hj
        cases j with
        | zero =>
          change differences ds (shiftDiff d (fun x : R => x^0)) = 0
          have vanish : shiftDiff d (fun x : R => x^0) = 0 := by
            funext x
            simp [shiftDiff]
          rw [vanish, map_zero]
        | succ j =>
          change differences ds (shiftDiff d (fun x : R => x^(j+1))) = 0
          rw [shift_pow, map_sum]
          apply sum_eq_zero
          intro i hi
          have small : i < ds.length := by
            have h := mem_range.mp hi
            simp only [List.length_cons] at hj
            omega
          rw [map_smul, low i small, smul_zero]
      · change differences ds (shiftDiff d (fun x : R => x^(ds.length+1))) =
          fun _ => (((ds.length+1).factorial : ℕ) : R)*(d*ds.prod)
        rw [shift_pow, map_sum, sum_range_succ]
        have smalls : (∑ j ∈ range ds.length,
            differences ds ((((ds.length+1).choose j : R)*d^(ds.length+1-j)) •
              (fun x : R => x^j))) = 0 := by
          apply sum_eq_zero
          intro j hj
          rw [map_smul, low j (mem_range.mp hj), smul_zero]
        rw [smalls, zero_add, map_smul, top]
        funext x
        simp [Nat.factorial_succ]
        ring

theorem mixed_power_top (ds : List R) (x : R) :
    differences ds (fun t : R => t^ds.length) x =
      (ds.length.factorial : R)*ds.prod :=
  congrFun (diff_lower_top ds).2 x

private theorem differences_shift_commute (ds : List R) (d : R) (f : R → R) :
    differences ds (shiftDiff d f) = shiftDiff d (differences ds f) := by
  induction ds generalizing f with
  | nil => rfl
  | cons a ds ih =>
      change differences ds (shiftDiff a (shiftDiff d f)) =
        shiftDiff d (differences ds (shiftDiff a f))
      rw [← ih]
      congr 1
      funext x
      change (f (x+a+d)-f (x+a))-(f (x+d)-f x) =
        (f (x+d+a)-f (x+d))-(f (x+a)-f x)
      rw [show x+a+d=x+d+a by abel]
      abel

/-- The authentic value at zero gives the phase intercept, independently
of the actual signed or repeated shifts that were selected. -/
theorem mixed_power_affine (ds : List R) (x : R) :
    differences ds (fun t : R => t^(ds.length+1)) x =
      differences ds (fun t : R => t^(ds.length+1)) 0 +
        ((ds.length+1).factorial : R)*ds.prod*x := by
  let f : R → R := fun t => t^(ds.length+1)
  have top := mixed_power_top (x::ds) (0:R)
  change differences ds (shiftDiff x f) 0 =
    ((ds.length+1).factorial : R)*(x*ds.prod) at top
  rw [differences_shift_commute] at top
  change differences ds f (0+x)-differences ds f 0 =
    ((ds.length+1).factorial : R)*(x*ds.prod) at top
  rw [zero_add] at top
  change differences ds f x = differences ds f 0 + _
  linear_combination top

end OMA.MixedPowerDifferences

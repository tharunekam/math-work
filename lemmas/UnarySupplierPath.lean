import Init

/-! Exact integer cancellation along a path with one ordinary child per
vertex. Each entry g represents a multiplier 2^(g+1). -/
namespace UnarySupplierPath

def advance (value : Nat) : List Nat → Nat
  | [] => value
  | g :: rest => advance (2^(g+1)*value-1) rest

def width : List Nat → Nat
  | [] => 0
  | g :: rest => g+1+width rest

/-- Each internal step contributes a single bit at its remaining suffix width. -/
def offsets : List Nat → Nat
  | [] => 0
  | _ :: rest => 2^width rest + offsets rest

private theorem step_positive {v : Nat} (hv : 0 < v) (g : Nat) :
    1 < 2^(g+1)*v := by
  have power : (2 : Nat)^1 ≤ 2^(g+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have lower := Nat.mul_le_mul_left (2^(g+1)) hv
  simp only [Nat.mul_one] at lower
  omega

/-- Undo all subtractions by charging a single appropriately shifted bit at
each vertex of the path. -/
theorem cancel (jumps : List Nat) (v : Nat) (positive : 0 < v) :
    advance v jumps + offsets jumps = 2^width jumps*v := by
  induction jumps generalizing v with
  | nil => simp [advance, offsets, width]
  | cons g rest ih =>
    have step := step_positive positive g
    have restored : (2^(g+1)*v-1)+1 = 2^(g+1)*v := by omega
    change advance (2^(g+1)*v-1) rest + (2^width rest + offsets rest) =
      2^(g+1+width rest)*v
    calc
      _ = (advance (2^(g+1)*v-1) rest + offsets rest) + 2^width rest := by omega
      _ = 2^width rest * ((2^(g+1)*v-1)+1) := by
        rw [ih _ (by omega), Nat.mul_add, Nat.mul_one]
      _ = _ := by
        rw [restored, Nat.pow_add 2 (g+1) (width rest)]
        ac_rfl

/-- For a Mersenne terminal, the leading bit and all suffix bits account
exactly for the difference between the root and its enclosing power of two. -/
theorem mersenne_bits (jumps : List Nat) {u : Nat} (hu : 0 < u) :
    advance (2^u-1) jumps + (2^width jumps + offsets jumps) = 2^(u+width jumps) := by
  have power : (2 : Nat)^1 ≤ 2^u := Nat.pow_le_pow_right (by decide) hu
  have restore : 2^u-1+1=2^u := by omega
  calc
    _ = (advance (2^u-1) jumps + offsets jumps) + 2^width jumps := by omega
    _ = 2^width jumps * (2^u-1+1) := by
      rw [cancel _ _ (by omega), Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [restore, Nat.pow_add, Nat.mul_comm]

/-- A completely consecutive sequence of doubled parents has an explicit endpoint. -/
theorem doubled_prefix (length z : Nat) :
    advance (z+1) (List.replicate length 0) = 2^length*z+1 := by
  induction length generalizing z with
  | zero => simp [advance]
  | succ length ih =>
    rw [List.replicate_succ, advance]
    have next : 2^(0+1)*(z+1)-1=2*z+1 := by omega
    rw [next, ih, Nat.pow_succ, Nat.mul_assoc]

/-- Every jump has positive binary width, so the sum of its lost bits is
strictly below the full scale. -/
theorem offsets_lt_scale (jumps : List Nat) : offsets jumps < 2^width jumps := by
  induction jumps with
  | nil => decide
  | cons g rest ih =>
    change 2^width rest + offsets rest < 2^(g+1+width rest)
    rw [Nat.pow_add 2 (g+1)]
    have power : (2 : Nat)^1 ≤ 2^(g+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have twice := Nat.mul_le_mul_right (2^width rest) power
    omega

/-- The endpoint is strictly above the geometric lower bound for a path
beginning with v. Cancelling the path Euler factors then gives the uniform
product bound (v+1)/(v-1), whenever v>1. -/
theorem path_lower (jumps : List Nat) (v : Nat) (hv : 0 < v) :
    2^width jumps*(v-1) < advance v jumps := by
  have account := cancel jumps v hv
  have lost := offsets_lt_scale jumps
  have restored : (v-1)+1=v := by omega
  have scaled : 2^width jumps*v = 2^width jumps*(v-1)+2^width jumps := by
    calc
      _ = 2^width jumps*((v-1)+1) := by rw [restored]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  omega

end UnarySupplierPath

import Lean

namespace RemoteMoment

/-- Inserting the first weight implements the rising-factorial subset moment. -/
def moment : List Nat → Nat → Nat
  | [], _ => 1
  | x :: xs, d => moment xs d + d * x * moment xs (d + 1)

private theorem addMod {p a b u v : Nat}
    (ha : a % p = b % p) (hu : u % p = v % p) :
    (a + u) % p = (b + v) % p := by
  calc
    _ = (a % p + u % p) % p := Nat.add_mod _ _ _
    _ = (b % p + v % p) % p := by rw [ha, hu]
    _ = _ := (Nat.add_mod _ _ _).symm

private theorem mulMod {p a b u v : Nat}
    (ha : a % p = b % p) (hu : u % p = v % p) :
    (a * u) % p = (b * v) % p := by
  calc
    _ = ((a % p) * (u % p)) % p := Nat.mul_mod _ _ _
    _ = ((b % p) * (v % p)) % p := by rw [ha, hu]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem order_mod (xs : List Nat) (p : Nat) {a b : Nat}
    (h : a % p = b % p) : moment xs a % p = moment xs b % p := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    exact addMod (ih h)
      (mulMod (mulMod h (show x % p = x % p from rfl))
        (ih (addMod h (show 1 % p = 1 % p from rfl))))

private theorem moment_zero (xs : List Nat) : moment xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [moment, Nat.zero_mul, Nat.add_zero, ih]

theorem exceptional_mod_three (xs : List Nat) : moment xs 3 % 3 = 1 := by
  calc
    _ = moment xs 0 % 3 := order_mod xs 3 (by decide)
    _ = 1 := by rw [moment_zero]

private theorem cancel_double_mod {p x : Nat} (hp : 0 < p)
    (h : x % p = (x + x) % p) : x % p = 0 := by
  let r := x % p
  change r = 0
  have hr : r < p := Nat.mod_lt _ hp
  have same : r = (r + r) % p := h.trans (Nat.add_mod _ _ _)
  by_cases small : r + r < p
  · rw [Nat.mod_eq_of_lt small] at same
    omega
  · have bound : r+r-p < p := by omega
    have decompose : r+r = p+(r+r-p) := by omega
    have drop : (p+(r+r-p)) % p = (0+(r+r-p)) % p :=
      addMod (show p % p = 0 % p by simp) rfl
    have reduced : (r+r) % p = r+r-p := by
      calc
        _ = (p+(r+r-p)) % p := congrArg (fun n : Nat => n % p) decompose
        _ = (0+(r+r-p)) % p := drop
        _ = _ := by rw [Nat.zero_add, Nat.mod_eq_of_lt bound]
    rw [reduced] at same
    omega

/-- With the smaller ordinary terminal at gap two, the common stationary
    moment has zero residue modulo K-1. The weights may be arbitrary naturals. -/
theorem gap_two_constant_mod (C B : List Nat) (K : Nat) (hK : 1 < K)
    (base : moment C 1 = moment B 3)
    (top : moment C K = (K+1) * moment B (K+2)) :
    moment C 1 % (K-1) = 0 := by
  let p := K-1
  have hp : 0 < p := by dsimp [p]; omega
  have hrepr : K = p+1 := by dsimp [p]; omega
  have hk : K % p = 1 % p := by
    calc
      _ = (p+1) % p := congrArg (fun n : Nat => n % p) hrepr
      _ = (0+1) % p := addMod (show p % p = 0 % p by simp) rfl
      _ = _ := rfl
  have hk1 : (K+1) % p = 2 % p := addMod hk rfl
  have hk2 : (K+2) % p = 3 % p := addMod hk rfl
  have e : moment B (K+2) % p = moment C 1 % p :=
    (order_mod B p hk2).trans (congrArg (fun n : Nat => n % p) base.symm)
  apply cancel_double_mod hp
  calc
    _ = moment C K % p := (order_mod C p hk).symm
    _ = ((K+1) * moment B (K+2)) % p := congrArg (fun n : Nat => n % p) top
    _ = (2 * moment C 1) % p := mulMod hk1 e
    _ = _ := congrArg (fun n : Nat => n % p) (by omega)

theorem smaller_ordinary_gap_two (C B : List Nat) (K : Nat) (hk : K % 3 = 1)
    (base : moment C 1 = moment B 3) :
    moment C K ≠ (K+1) * moment B (K+2) := by
  have k1 : (K+1) % 3 = 2 % 3 := addMod (b := 1) hk rfl
  have k2 : (K+2) % 3 = 0 % 3 := addMod (b := 1) (v := 2) hk rfl
  have left : moment C K % 3 = 1 :=
    (order_mod C 3 (b := 1) hk).trans
      ((congrArg (fun n : Nat => n % 3) base).trans (exceptional_mod_three B))
  have rightBase : moment B (K+2) % 3 = 1 % 3 := by
    calc
      _ = moment B 0 % 3 := order_mod B 3 k2
      _ = _ := by rw [moment_zero]
  intro top
  have right : ((K+1) * moment B (K+2)) % 3 = 2 % 3 := mulMod k1 rightBase
  have impossible := left.symm.trans ((congrArg (fun n : Nat => n % 3) top).trans right)
  omega

/-- K=64 is the missing orientation in the all-speed order-64 exclusion. -/
theorem order64_smaller_ordinary (C B : List Nat) (base : moment C 1 = moment B 3) :
    moment C 64 ≠ 65 * moment B 66 :=
  smaller_ordinary_gap_two C B 64 (by decide) base

def rising (K : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rising K n * (K+n)

private theorem rising_mod_three (K t : Nat) (hk : K % 3 = 1) :
    rising K (t+3) % 3 = 0 := by
  have k2 : (K+2) % 3 = 0 % 3 := addMod (b := 1) (v := 2) hk rfl
  induction t with
  | zero =>
    change (rising K 2 * (K+2)) % 3 = 0
    calc
      _ = (rising K 2 * 0) % 3 := mulMod rfl k2
      _ = _ := by simp
  | succ t ih =>
    change (rising K (t+3) * (K+(t+3))) % 3 = 0
    calc
      _ = (0 * (K+(t+3))) % 3 := mulMod (b := 0) ih rfl
      _ = _ := by simp

private theorem two_power_mod_three (n : Nat) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    have step : 2^(n+1) % 3 = ((2^n % 3) * (2 % 3)) % 3 := by
      rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · right; exact step.trans (by rw [h] <;> decide)
    · left; exact step.trans (by rw [h] <;> decide)

/-- F is obtained from the rising product by removing any dyadic factor.
    Every gap at least three is excluded when the smaller ordinary order is 1 modulo 3. -/
theorem smaller_ordinary_large_gap (C B : List Nat) (K t F shift : Nat)
    (hk : K % 3 = 1) (factor : rising K (t+3) = F * 2^shift)
    (base : moment C 1 = moment B 3) :
    moment C K ≠ F * moment B (K+(t+3)) := by
  have hz := rising_mod_three K t hk
  rw [factor, Nat.mul_mod] at hz
  have small := Nat.mod_lt F (show 0 < 3 by decide)
  have fz : F % 3 = 0 := by
    have opts : F % 3 = 0 ∨ F % 3 = 1 ∨ F % 3 = 2 := by omega
    rcases opts with f | f | f
    · exact f
    · rcases two_power_mod_three shift with h | h <;> rw [f, h] at hz <;> omega
    · rcases two_power_mod_three shift with h | h <;> rw [f, h] at hz <;> omega
  have left : moment C K % 3 = 1 :=
    (order_mod C 3 (b := 1) hk).trans
      ((congrArg (fun n : Nat => n % 3) base).trans (exceptional_mod_three B))
  intro top
  have right : (F * moment B (K+(t+3))) % 3 = 0 := by
    rw [Nat.mul_mod, fz, Nat.zero_mul] <;> decide
  have impossible := left.symm.trans ((congrArg (fun n : Nat => n % 3) top).trans right)
  omega

private theorem four_power_mod_three (n : Nat) : 4^n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      4^(n+1) % 3 = (4^n * 4) % 3 := by rw [Nat.pow_succ]
      _ = (1 * 1) % 3 := mulMod (b := 1) (v := 1) ih (by decide)
      _ = _ := by decide

theorem even_exponent_gap_two (C B : List Nat) (n : Nat)
    (base : moment C 1 = moment B 3) :
    moment C (4^n) ≠ (4^n+1) * moment B (4^n+2) :=
  smaller_ordinary_gap_two C B (4^n) (four_power_mod_three n) base

theorem even_exponent_large_gap (C B : List Nat) (n t F shift : Nat)
    (factor : rising (4^n) (t+3) = F * 2^shift)
    (base : moment C 1 = moment B 3) :
    moment C (4^n) ≠ F * moment B (4^n+(t+3)) :=
  smaller_ordinary_large_gap C B (4^n) t F shift (four_power_mod_three n) factor base

end RemoteMoment

#print axioms RemoteMoment.gap_two_constant_mod
#print axioms RemoteMoment.smaller_ordinary_gap_two
#print axioms RemoteMoment.order64_smaller_ordinary
#print axioms RemoteMoment.smaller_ordinary_large_gap

#print axioms RemoteMoment.even_exponent_gap_two
#print axioms RemoteMoment.even_exponent_large_gap

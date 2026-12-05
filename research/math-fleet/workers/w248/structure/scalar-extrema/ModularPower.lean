import ScalarTrace

namespace MO515077.ModularPower

structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def mul (x y : Matrix) : Matrix :=
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
   x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩

def det (x : Matrix) : Int := x.a*x.d - x.b*x.c
def tr (x : Matrix) : Int := x.a + x.d
def identity : Matrix := ⟨1,0,0,1⟩
def B : Matrix := ⟨10,3,3,1⟩

def power : Nat → Matrix
  | 0 => identity
  | k+1 => mul (power k) B

def U : Nat → Int
  | 0 => 0
  | 1 => 1
  | k+2 => 11 * U (k+1) - U k

theorem mul_assoc (x y z : Matrix) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  simp only [mul, Matrix.mk.injEq]
  grind

theorem mul_one (x : Matrix) : mul x identity = x := by
  cases x
  simp [mul, identity]

theorem det_mul (x y : Matrix) : det (mul x y) = det x * det y := by
  cases x; cases y
  simp only [det, mul]
  grind

theorem power_add (i j : Nat) : power (i+j) = mul (power i) (power j) := by
  induction j with
  | zero => simp [power, mul_one]
  | succ j ih =>
    change mul (power (i+j)) B = mul (power i) (mul (power j) B)
    rw [ih, mul_assoc]

theorem det_power (i : Nat) : det (power i) = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [power, det_mul, ih]
    decide

/-- The actual integer matrix power, with its two off-diagonal entries
and its diagonal residue explicit. -/
theorem power_entries (k : Nat) :
    power (k+1) =
      ⟨10*U (k+1)-U k, 3*U (k+1), 3*U (k+1), U (k+1)-U k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mul (power (k+1)) B = _
    rw [ih]
    simp only [U, mul, B, Matrix.mk.injEq]
    omega

/-- One common scalar residue for every power in the first family. -/
theorem power_scalar_entries (k : Nat) :
    let n := 3*U (k+1)
    let u := U (k+1)-U k
    (power (k+1)).a = u + 3*n ∧ (power (k+1)).b = n ∧
    (power (k+1)).c = n ∧ (power (k+1)).d = u := by
  rw [power_entries]
  dsimp
  omega

theorem U_growth (k : Nat) : 0 ≤ U k ∧ 10*U k ≤ U (k+1) ∧ 1 ≤ U (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 ≤ U (k+1) ∧ 10*U (k+1) ≤ 11*U (k+1) - U k ∧
      1 ≤ 11*U (k+1) - U k
    omega

theorem trace_doubling (k : Nat) :
    tr (power (k+k)) = tr (power k) * tr (power k) - 2 := by
  rw [power_add]
  have h := det_power k
  cases hm : power k with
  | mk a b c d =>
    rw [hm] at h
    simp only [tr, mul, det] at *
    grind


theorem identity_mod_three (k : Nat) :
    ∃ p q r s : Int, (power k).a=1+3*p ∧ (power k).b=3*q ∧
      (power k).c=3*r ∧ (power k).d=1+3*s := by
  induction k with
  | zero => exact ⟨0,0,0,0,by decide⟩
  | succ k ih =>
    obtain ⟨p,q,r,s,ha,hb,hc,hd⟩ := ih
    refine ⟨3+10*p+3*q,1+3*p+q,10*r+1+3*s,3*r+s,?_⟩
    change (power k).a*10+(power k).b*3 = _ ∧
      (power k).a*3+(power k).b*1 = _ ∧
      (power k).c*10+(power k).d*3 = _ ∧
      (power k).c*3+(power k).d*1 = _
    omega

/-- The trace family's exact integer power reduces to the same named scalar
in both diagonal positions at level three times the trace. -/
theorem doubled_power_scalar (k : Nat) :
    let level := 3 * tr (power k)
    let u := tr (power k) - 1
    level ∣ (power (k+k)).a-u ∧ level ∣ (power (k+k)).b ∧
    level ∣ (power (k+k)).c ∧ level ∣ (power (k+k)).d-u := by
  obtain ⟨p,q,r,s,ha,hb,hc,hd⟩ := identity_mod_three k
  have H := MO515077.ScalarTrace.trace_level_scalar _ _ _ _ p q r s ha hb hc hd (det_power k)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := H
  rw [power_add]
  exact ⟨⟨p,e₁⟩,⟨q,e₂⟩,⟨r,e₃⟩,⟨s,e₄⟩⟩

/-- A nonnegative number no larger than half a modulus has least absolute
value among all of its integer lifts. -/
theorem minimal_trace (m t a : Int) (hm : 0 ≤ m) (interval : 2*t ≤ m)
    (congruent : m ∣ a-t) : t ≤ a ∨ a ≤ -t := by
  obtain ⟨j,hj⟩ := congruent
  by_cases pos : 0 ≤ j
  · left
    have h := Int.mul_nonneg hm pos
    omega
  · right
    have h := Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hm
    simp only [Int.mul_neg, Int.mul_one] at h
    omega

#print axioms identity_mod_three
#print axioms doubled_power_scalar
#print axioms minimal_trace

#print axioms power_entries
#print axioms power_scalar_entries
#print axioms U_growth
#print axioms trace_doubling

end MO515077.ModularPower

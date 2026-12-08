import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling

/-- A recurrence on natural indices with values in the field of the chosen prime. -/
def fibR (R : Type*) [CommRing R] (n : ℕ) : R := (Nat.fib n : R)

theorem fibR_zero (R : Type*) [CommRing R] : fibR R 0 = 0 := by simp [fibR]
theorem fibR_one (R : Type*) [CommRing R] : fibR R 1 = 1 := by simp [fibR]
theorem fibR_step (R : Type*) [CommRing R] (n : ℕ) :
    fibR R (n+2) = fibR R n + fibR R (n+1) := by
  simp only [fibR, Nat.fib_add_two, Nat.cast_add]
  ring

theorem period_reduce {α : Type*} (f : ℕ → α) (d : ℕ)
    (period : ∀ n, f (n+d)=f n) (n : ℕ) : f n = f (n%d) := by
  have walk (r k : ℕ) : f (r+d*k)=f r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, period, ih]
  calc
    f n = f (n%d+d*(n/d)) := congrArg f (Nat.mod_add_div n d).symm
    _ = f (n%d) := walk _ _

theorem shift_scalar {R : Type*} [CommRing R] (L : ℕ) (a : R)
    (h0 : fibR R L=0) (h1 : fibR R (L+1)=a) (n : ℕ) :
    fibR R (L+n)=a*fibR R n ∧ fibR R (L+n+1)=a*fibR R (n+1) := by
  induction n with
  | zero => simpa only [Nat.add_zero, fibR_zero, fibR_one, mul_zero, mul_one] using And.intro h0 h1
  | succ n ih =>
    constructor
    · simpa only [Nat.add_assoc] using ih.2
    · change fibR R (L+(n+1)+1)=a*fibR R (n+2)
      rw [show L+(n+1)+1=L+n+2 by omega, fibR_step, fibR_step,
        ih.1, ih.2, mul_add]

theorem shift_neg {R : Type*} [CommRing R] (L : ℕ)
    (h0 : fibR R L=0) (h1 : fibR R (L+1)=(-1:R)) (n : ℕ) :
    fibR R (n+L) = -fibR R n := by
  simpa only [Nat.add_comm n L, neg_one_mul] using (shift_scalar L (-1:R) h0 h1 n).1

theorem one_full_period {R : Type*} [CommRing R] (L : ℕ)
    (anti : ∀ n, fibR R (n+L)= -fibR R n) (n : ℕ) :
    fibR R n = fibR R (n%(2*L)) := by
  apply period_reduce (fibR R) (2*L)
  intro i
  rw [show i+2*L=i+L+L by omega, anti, anti, neg_neg]

theorem square_half_period {R : Type*} [CommRing R] (L : ℕ)
    (anti : ∀ n, fibR R (n+L)= -fibR R n) (n : ℕ) :
    (fibR R n)^2 = (fibR R (n%L))^2 := by
  apply period_reduce (fun t => (fibR R t)^2) L
  intro i
  rw [anti]
  ring

theorem local_ordinary {R : Type*} [CommRing R] (n : ℕ)
    (h0 : fibR R (n+3)=0) (h1 : fibR R (n+4)=(-1:R)) :
    fibR R n = -2 ∧ fibR R (n+6) = -2 := by
  have e0 := fibR_step R n
  have e1 := fibR_step R (n+1)
  have e2 := fibR_step R (n+2)
  have e3 := fibR_step R (n+3)
  have e4 := fibR_step R (n+4)
  constructor
  · linear_combination 2*h1-3*h0-2*e2+e1-e0
  · linear_combination e4+e3+2*h1+h0

theorem local_square {R : Type*} [CommRing R] (n : ℕ)
    (trace : 2*fibR R (n+5)=fibR R (n+4)) :
    2*fibR R n=7*fibR R (n+4) ∧
    2*fibR R (n+8)=7*fibR R (n+4) := by
  have e0 := fibR_step R n
  have e1 := fibR_step R (n+1)
  have e2 := fibR_step R (n+2)
  have e3 := fibR_step R (n+3)
  have e4 := fibR_step R (n+4)
  have e5 := fibR_step R (n+5)
  have e6 := fibR_step R (n+6)
  constructor
  · linear_combination -3*trace+6*e3-4*e2+2*e1-2*e0
  · linear_combination 3*trace+2*e6+2*e5+4*e4

theorem squared_value {R : Type*} [Field R] {u z m : R}
    (unit20 : (20:R)≠0) (norm : 5*u^2 = -4)
    (row : 2*z=7*u) (choice : 5*m^2 = -94) :
    m^2+9-z^2=0 := by
  apply (mul_eq_zero.mp (show (20:R)*(m^2+9-z^2)=0 by
    linear_combination 4*choice - 49*norm - 5*(2*z+7*u)*row)).resolve_left unit20

end A154258.AxisDoubling

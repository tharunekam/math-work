module

prelude
public import CoreCandidateCatalog
import Init.RCases

@[expose] public section
set_option autoImplicit false

namespace A154258.ResidueCertificate.Core.FibModPeriod

theorem recur (n : Nat) : fib (n+2) = fib n + fib (n+1) := rfl

abbrev Cong (d x y : Nat) := x % d = y % d

theorem add_cong {d a b x y : Nat} (ha : Cong d a x) (hb : Cong d b y) :
    Cong d (a+b) (x+y) := by
  change (a+b)%d=(x+y)%d
  rw [Nat.add_mod, Nat.add_mod x y, ha, hb]

theorem mul_cong {d a b x y : Nat} (ha : Cong d a x) (hb : Cong d b y) :
    Cong d (a*b) (x*y) := by
  change (a*b)%d=(x*y)%d
  rw [Nat.mul_mod, Nat.mul_mod x y, ha, hb]

/-- Translation by m acts linearly on Fibonacci residues modulo F_m. -/
theorem shift (m j : Nat) : Cong (fib m) (fib (m+j)) (fib (m+1)*fib j) := by
  suffices ∀ i, Cong (fib m) (fib (m+i)) (fib (m+1)*fib i) ∧
      Cong (fib m) (fib (m+(i+1))) (fib (m+1)*fib (i+1)) from (this j).1
  intro i
  induction i with
  | zero =>
    constructor
    · change fib m % fib m = (fib (m+1)*0)%fib m
      simp
    · change _ = (fib (m+1)*1)%fib m
      simp
  | succ i h =>
    refine ⟨h.2, ?_⟩
    change Cong (fib m) (fib ((m+i)+2)) (fib (m+1)*fib (i+2))
    rw [recur (m+i), recur i, Nat.mul_add]
    exact add_cong h.1 h.2

private def Pos (n : Nat) :=
  fib (n+1)*fib (n+1) = fib n*(fib n+fib (n+1))+1
private def Neg (n : Nat) :=
  fib n*(fib n+fib (n+1)) = fib (n+1)*fib (n+1)+1

private theorem flip_pos (n : Nat) (h : Pos n) : Neg (n+1) := by
  unfold Pos at h
  unfold Neg
  rw [recur n]
  simp only [Nat.mul_add,Nat.add_mul] at *
  omega

private theorem flip_neg (n : Nat) (h : Neg n) : Pos (n+1) := by
  unfold Neg at h
  unfold Pos
  rw [recur n]
  simp only [Nat.mul_add,Nat.add_mul] at *
  omega

/-- Positive-sign Cassini identity at every even index, including zero. -/
theorem cassini_even (k : Nat) :
    fib (2*k+1)*fib (2*k+1) = fib (2*k)*(fib (2*k)+fib (2*k+1))+1 := by
  change Pos (2*k)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    exact flip_neg _ (flip_pos _ ih)

theorem unit_square (k : Nat) :
    Cong (fib (2*k)) (fib (2*k+1)*fib (2*k+1)) 1 := by
  unfold Cong
  rw [cassini_even]
  simp [Nat.add_mod]

/-- Twice every even index is a period for the underlying Fibonacci residues. -/
theorem double_period (k j : Nat) :
    Cong (fib (2*k)) (fib (4*k+j)) (fib j) := by
  let m:=2*k
  let u:=fib (m+1)
  change Cong (fib m) (fib (4*k+j)) (fib j)
  rw [show 4*k+j=m+(m+j) by dsimp [m]; omega]
  calc
    _ = (u*fib (m+j))%fib m := shift m _
    _ = (u*(u*fib j))%fib m := mul_cong rfl (shift m j)
    _ = ((u*u)*fib j)%fib m := by rw [Nat.mul_assoc]
    _ = (1*fib j)%fib m := mul_cong (unit_square k) rfl
    _ = _ := by rw [Nat.one_mul]

private theorem square_mul (u x : Nat) : (u*x)*(u*x)=(u*u)*(x*x) := by
  simp only [Nat.mul_left_comm, Nat.mul_comm]

private theorem square_unit {u d : Nat} (x : Nat) (h : Cong d (u*u) 1) :
    Cong d ((u*x)*(u*x)) (x*x) := by
  rw [square_mul]
  exact (mul_cong h (rfl : Cong d (x*x) (x*x))).trans (by rw [Nat.one_mul])

theorem square_period (k j : Nat) :
    Cong (fib (2*k)) (fib (2*k+j)^2) (fib j^2) := by
  rw [Nat.pow_two, Nat.pow_two]
  exact (mul_cong (shift (2*k) j) (shift (2*k) j)).trans
    (square_unit _ (unit_square k))

#print axioms shift
#print axioms cassini_even
#print axioms double_period
#print axioms square_period

end A154258.ResidueCertificate.Core.FibModPeriod

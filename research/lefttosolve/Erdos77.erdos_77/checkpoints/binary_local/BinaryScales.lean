prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow

namespace Erdos77BinaryScale

/-- Each bump rises by one until a height of 9a. -/
def bump (a n : Nat) : Nat := min (n-3*a) (9*a)

def peaks (j n : Nat) : Nat :=
  match j with
  | 0 => bump 1 n
  | i+1 => max (peaks i n) (bump (4^(i+1)) n)

def exponent (n : Nat) : Nat := max (2*n/3) (peaks n n)

def size (n : Nat) : Nat := 2^(exponent n)

private theorem geom_grows (i : Nat) : i+1 ≤ 4^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

private theorem peaks_bound {j n b : Nat} (h : ∀ i, i ≤ j → bump (4^i) n ≤ b) : peaks j n ≤ b := by
  induction j with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ j ih =>
    change max (peaks j n) (bump (4^(j+1)) n) ≤ b
    have hl := ih (fun i hi => h i (by omega))
    have hr := h (j+1) (Nat.le_refl _)
    omega

private theorem peaks_hit {i j n : Nat} (hi : i ≤ j) : bump (4^i) n ≤ peaks j n := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    change bump (4^i) n ≤ max (peaks j n) (bump (4^(j+1)) n)
    by_cases hi' : i ≤ j
    · have p := ih hi'; omega
    · have e : i=j+1 := by omega
      subst i
      omega

private theorem bump_step (a n : Nat) : bump a n ≤ bump a (n+1) ∧ bump a (n+1) ≤ bump a n+1 := by
  unfold bump
  omega

private theorem peaks_step (j n : Nat) : peaks j n ≤ peaks j (n+1) ∧ peaks j (n+1) ≤ peaks j n+1 := by
  induction j with
  | zero => exact bump_step 1 n
  | succ j ih =>
    have b := bump_step (4^(j+1)) n
    simp only [peaks]
    omega

/-- The integer exponent is monotone and changes by at most one in a single step. -/
theorem exponent_step (n : Nat) : exponent n ≤ exponent (n+1) ∧ exponent (n+1) ≤ exponent n+1 := by
  have p := peaks_step n n
  have t := geom_grows (n+1)
  have z : bump (4^(n+1)) (n+1) = 0 := by unfold bump; omega
  change max (2*n/3) (peaks n n) ≤ max (2*(n+1)/3) (max (peaks n (n+1)) (bump (4^(n+1)) (n+1))) ∧
    max (2*(n+1)/3) (max (peaks n (n+1)) (bump (4^(n+1)) (n+1))) ≤ max (2*n/3) (peaks n n)+1
  rw [z]
  omega

/-- The exponent stays between the two prescribed linear rates at every order. -/
theorem exponent_bounds (n : Nat) : 2*n/3 ≤ exponent n ∧ exponent n ≤ 3*n/4 := by
  have hb : peaks n n ≤ 3*n/4 := by
    apply peaks_bound
    intro i _
    unfold bump
    omega
  unfold exponent
  omega

/-- The lower rate is exact at n=6·4^j. -/
theorem lower_scale (j : Nat) : exponent (6*4^j) = 4*4^j := by
  have hp : peaks (6*4^j) (6*4^j) ≤ 4*4^j := by
    apply peaks_bound
    intro i _
    by_cases hi : i < j
    · have q := Nat.pow_le_pow_of_le (a := 4) (by decide) (show i+1 ≤ j by omega)
      rw [Nat.pow_succ] at q
      unfold bump
      omega
    · have q := Nat.pow_le_pow_of_le (a := 4) (by decide) (show j ≤ i by omega)
      unfold bump
      omega
  unfold exponent
  omega

/-- The upper rate is exact at n=12·4^j. -/
theorem upper_scale (j : Nat) : exponent (12*4^j) = 9*4^j := by
  have jle := geom_grows j
  have p := peaks_hit (n := 12*4^j) (i := j) (j := 12*4^j) (by omega)
  have h := exponent_bounds (12*4^j)
  unfold bump at p
  unfold exponent at h ⊢
  omega

theorem size_step (n : Nat) : size n ≤ size (n+1) ∧ size (n+1) ≤ 2*size n := by
  have h := exponent_step n
  have lo := Nat.pow_le_pow_of_le (a := 2) (by decide) h.1
  have hi := Nat.pow_le_pow_of_le (a := 2) (by decide) h.2
  rw [Nat.pow_succ] at hi
  unfold size
  omega

theorem size_lower_scale (j : Nat) : size (6*4^j) = 2^(4*4^j) := by rw [size, lower_scale]
theorem size_upper_scale (j : Nat) : size (12*4^j) = 2^(9*4^j) := by rw [size, upper_scale]

end Erdos77BinaryScale

#print axioms Erdos77BinaryScale.exponent_step
#print axioms Erdos77BinaryScale.exponent_bounds
#print axioms Erdos77BinaryScale.lower_scale
#print axioms Erdos77BinaryScale.upper_scale
#print axioms Erdos77BinaryScale.size_step
#print axioms Erdos77BinaryScale.size_lower_scale
#print axioms Erdos77BinaryScale.size_upper_scale

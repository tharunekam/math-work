import Std

/-!
Finite dyadic shell arithmetic, session sess-20261211-2243-7759.

This formalizes identity (2) in the released dyadic regularity checkpoint of
sess-20261209-0816-mean-6b31, building on W96's endpoint-weight criterion and
the existing work of session 3727. Mathematical attribution remains with
those contributors; this session supplies the exact finite Nat proof.

For a counting sequence F, cumulative F k represents 2^k T_k and shell F k
represents 2^k W_k. Their common-denominator identity is
  2 * shell F k = cumulative F k + F k.
The sum theorems below use the actual List.range finite sum, including the
initial shell. No positive starting value or strictly increasing profile is
assumed. These are finite support statements only: neither the registered
H2 nor nonexistence of a regular critical Sidon profile is proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DyadicShellIdentity7759

/-- Sum over the inclusive finite interval 0,...,k. -/
def sumThrough (f : Nat → Nat) (k : Nat) : Nat :=
  ((List.range (k + 1)).map f).sum

theorem sumThrough_zero (f : Nat → Nat) : sumThrough f 0 = f 0 := by
  simp [sumThrough]

theorem sumThrough_succ (f : Nat → Nat) (k : Nat) :
    sumThrough f (k + 1) = sumThrough f k + f (k + 1) := by
  simp [sumThrough, List.range_succ, List.map_append, List.sum_append, Nat.add_assoc]

theorem sumThrough_congr (f g : Nat → Nat) (k : Nat)
    (h : ∀ j, j ≤ k → f j = g j) : sumThrough f k = sumThrough g k := by
  induction k with
  | zero => simpa [sumThrough_zero] using h 0 (Nat.le_refl 0)
  | succ k ih =>
      rw [sumThrough_succ, sumThrough_succ]
      rw [ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))), h (k + 1) (Nat.le_refl _)]

theorem sumThrough_mul (f : Nat → Nat) (c k : Nat) :
    sumThrough (fun j => c * f j) k = c * sumThrough f k := by
  induction k with
  | zero => simp [sumThrough_zero]
  | succ k ih => simp [sumThrough_succ, ih, Nat.mul_add]

/-- The integer numerator of the weighted sum with denominator 2^k. -/
def weightedPrefix (F : Nat → Nat) (k : Nat) : Nat :=
  sumThrough (fun j => F j * 2 ^ (k - j)) k

theorem weightedPrefix_zero (F : Nat → Nat) : weightedPrefix F 0 = F 0 := by
  simp [weightedPrefix, sumThrough_zero]

theorem weightedPrefix_succ (F : Nat → Nat) (k : Nat) :
    weightedPrefix F (k + 1) = 2 * weightedPrefix F k + F (k + 1) := by
  have hterm : ∀ j, j ≤ k →
      F j * 2 ^ (k + 1 - j) = 2 * (F j * 2 ^ (k - j)) := by
    intro j hj
    have hexp : k + 1 - j = (k - j) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    simp [Nat.mul_comm, Nat.mul_left_comm]
  have hsum := sumThrough_congr
    (fun j => F j * 2 ^ (k + 1 - j))
    (fun j => 2 * (F j * 2 ^ (k - j))) k hterm
  simp only [weightedPrefix, sumThrough_succ]
  rw [hsum, sumThrough_mul]
  simp

theorem weightedPrefix_split (F : Nat → Nat) (k : Nat) :
    weightedPrefix F k = F 0 * 2 ^ k +
      ((List.range k).map (fun j => F (j + 1) * 2 ^ (k - (j + 1)))).sum := by
  simp [weightedPrefix, sumThrough, List.range_succ_eq_map, List.map_map]
  rfl

/-- Scaled cumulative dyadic count. -/
def cumulative (F : Nat → Nat) : Nat → Nat
  | 0 => F 0
  | k + 1 => 2 * cumulative F k + F (k + 1)

/-- The first shell is F(0); later shells are the natural increments. -/
def increment (F : Nat → Nat) : Nat → Nat
  | 0 => F 0
  | k + 1 => F (k + 1) - F k

/-- Scaled weighted shell count, retaining the initial shell. -/
def shell (F : Nat → Nat) : Nat → Nat
  | 0 => F 0
  | k + 1 => 2 * shell F k + (F (k + 1) - F k)

theorem cumulative_eq_weightedPrefix (F : Nat → Nat) (k : Nat) :
    cumulative F k = weightedPrefix F k := by
  induction k with
  | zero => simp [cumulative, weightedPrefix_zero]
  | succ k ih => simp [cumulative, weightedPrefix_succ, ih]

/-- Explicit sum: sum over j ≤ k of F(j) 2^(k-j). -/
theorem cumulative_eq_sum (F : Nat → Nat) (k : Nat) :
    cumulative F k =
      ((List.range (k + 1)).map (fun j => F j * 2 ^ (k - j))).sum :=
  cumulative_eq_weightedPrefix F k

theorem shell_eq_cumulative_increments (F : Nat → Nat) (k : Nat) :
    shell F k = cumulative (increment F) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shell, cumulative, increment, ih]

theorem shell_eq_weightedPrefix (F : Nat → Nat) (k : Nat) :
    shell F k = weightedPrefix (increment F) k := by
  rw [shell_eq_cumulative_increments, cumulative_eq_weightedPrefix]

/-- Explicit increment sum, with increment(0)=F(0). -/
theorem shell_eq_increment_sum (F : Nat → Nat) (k : Nat) :
    shell F k =
      ((List.range (k + 1)).map (fun j => increment F j * 2 ^ (k - j))).sum :=
  shell_eq_weightedPrefix F k

/-- Explicit separated initial shell and j=1,...,k difference sum. -/
theorem shell_eq_difference_sum (F : Nat → Nat) (k : Nat) :
    shell F k = F 0 * 2 ^ k +
      ((List.range k).map
        (fun j => (F (j + 1) - F j) * 2 ^ (k - (j + 1)))).sum := by
  rw [shell_eq_weightedPrefix, weightedPrefix_split]
  rfl

/-- Finite monotonicity through k is enough for the exact identity. -/
theorem shell_identity_of_steps (F : Nat → Nat) (k : Nat)
    (h : ∀ j, j < k → F j ≤ F (j + 1)) :
    2 * shell F k = cumulative F k + F k := by
  induction k with
  | zero => simp [shell, cumulative, Nat.two_mul]
  | succ k ih =>
      have hprev := ih (fun j hj => h j (by omega))
      have hstep := h k (by omega)
      simp only [shell, cumulative]
      omega

/-- Common-denominator form of 2 W_k = T_k + a_k. -/
theorem shell_identity (F : Nat → Nat)
    (h : ∀ i j, i ≤ j → F i ≤ F j) (k : Nat) :
    2 * shell F k = cumulative F k + F k :=
  shell_identity_of_steps F k (fun j _ => h j (j + 1) (Nat.le_succ j))

theorem endpoint_le_cumulative (F : Nat → Nat) (k : Nat) :
    F k ≤ cumulative F k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => simp only [cumulative]; omega

/-- The upper comparison even survives a nonmonotone input sequence. -/
theorem shell_le_cumulative (F : Nat → Nat) (k : Nat) :
    shell F k ≤ cumulative F k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      have hdiff : F (k + 1) - F k ≤ F (k + 1) := Nat.sub_le _ _
      simp only [shell, cumulative]
      omega

theorem cumulative_le_twice_shell (F : Nat → Nat)
    (h : ∀ i j, i ≤ j → F i ≤ F j) (k : Nat) :
    cumulative F k ≤ 2 * shell F k := by
  have hi := shell_identity F h k
  omega

/-- Exact finite two-sided comparison, with no positivity assumption. -/
theorem two_sided (F : Nat → Nat)
    (h : ∀ i j, i ≤ j → F i ≤ F j) (k : Nat) :
    cumulative F k ≤ 2 * shell F k ∧ shell F k ≤ cumulative F k :=
  ⟨cumulative_le_twice_shell F h k, shell_le_cumulative F k⟩

theorem cumulative_step_le (F : Nat → Nat) (k : Nat) :
    cumulative F k ≤ cumulative F (k + 1) := by
  simp only [cumulative]
  omega

theorem shell_step_le (F : Nat → Nat) (k : Nat) :
    shell F k ≤ shell F (k + 1) := by
  simp only [shell]
  omega

theorem zero_profile (k : Nat) :
    cumulative (fun _ => 0) k = 0 ∧ shell (fun _ => 0) k = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => simp [cumulative, shell, ih.1, ih.2]

/-- Vanishing is compatible with, and detected by, the finite comparison. -/
theorem shell_eq_zero_iff (F : Nat → Nat)
    (h : ∀ i j, i ≤ j → F i ≤ F j) (k : Nat) :
    shell F k = 0 ↔ cumulative F k = 0 := by
  have hlo := cumulative_le_twice_shell F h k
  have hhi := shell_le_cumulative F k
  omega

end DyadicShellIdentity7759

#print axioms DyadicShellIdentity7759.sumThrough_zero
#print axioms DyadicShellIdentity7759.sumThrough_succ
#print axioms DyadicShellIdentity7759.sumThrough_congr
#print axioms DyadicShellIdentity7759.sumThrough_mul
#print axioms DyadicShellIdentity7759.weightedPrefix_zero
#print axioms DyadicShellIdentity7759.weightedPrefix_succ
#print axioms DyadicShellIdentity7759.weightedPrefix_split
#print axioms DyadicShellIdentity7759.cumulative_eq_weightedPrefix
#print axioms DyadicShellIdentity7759.shell_eq_cumulative_increments
#print axioms DyadicShellIdentity7759.shell_eq_weightedPrefix
#print axioms DyadicShellIdentity7759.cumulative_eq_sum
#print axioms DyadicShellIdentity7759.shell_eq_increment_sum
#print axioms DyadicShellIdentity7759.shell_eq_difference_sum
#print axioms DyadicShellIdentity7759.shell_identity_of_steps
#print axioms DyadicShellIdentity7759.shell_identity
#print axioms DyadicShellIdentity7759.endpoint_le_cumulative
#print axioms DyadicShellIdentity7759.shell_le_cumulative
#print axioms DyadicShellIdentity7759.cumulative_le_twice_shell
#print axioms DyadicShellIdentity7759.two_sided
#print axioms DyadicShellIdentity7759.cumulative_step_le
#print axioms DyadicShellIdentity7759.shell_step_le
#print axioms DyadicShellIdentity7759.zero_profile
#print axioms DyadicShellIdentity7759.shell_eq_zero_iff

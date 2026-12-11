import Std

/-!
# Finite square telescoping for natural cumulative weights

This is the scaled-integer finite square-recurrence support step in the
Erdős 1191(i) regularity argument recorded by session 6b31, building on W96's
endpoint criterion. It uses no asymptotic hypothesis and does not assert a
rational instantiation or a solution of the registered bounded-means problem.

Formalization: sess-20261211-2243-7759.
-/

namespace FiniteSquareTelescoping7759

/-- The cumulative weight before index `n`; the empty prefix is zero. -/
def prefixSum (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum a n + a n

/-- The empty prefix has weight zero. -/
@[simp] theorem prefix_zero (a : Nat → Nat) : prefixSum a 0 = 0 := rfl

/-- Adding the next weight gives the next prefix. -/
theorem prefix_succ (a : Nat → Nat) (n : Nat) :
    prefixSum a (n + 1) = prefixSum a n + a n := rfl

/-- Exact square increment, with no positivity assumptions on the weights. -/
theorem square_step (a : Nat → Nat) (n : Nat) :
    prefixSum a (n + 1) ^ 2 =
      prefixSum a n ^ 2 + a n * (prefixSum a (n + 1) + prefixSum a n) := by
  simp only [prefix_succ, Nat.pow_succ, Nat.pow_zero, Nat.mul_one,
    Nat.mul_add, Nat.mul_comm]
  omega

/-- The natural subtraction in a square increment loses no information. -/
theorem square_step_difference (a : Nat → Nat) (n : Nat) :
    prefixSum a (n + 1) ^ 2 - prefixSum a n ^ 2 =
      a n * (prefixSum a (n + 1) + prefixSum a n) := by
  rw [square_step]
  omega

/-- The square increment is between one and two copies of the terminal
prefix times the new weight. Zero weights and the first index are included. -/
theorem square_step_bounds (a : Nat → Nat) (n : Nat) :
    a n * prefixSum a (n + 1) ≤ prefixSum a (n + 1) ^ 2 - prefixSum a n ^ 2 ∧
    prefixSum a (n + 1) ^ 2 - prefixSum a n ^ 2 ≤ 2 * (a n * prefixSum a (n + 1)) := by
  rw [square_step_difference]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · have hp : prefixSum a n ≤ prefixSum a (n + 1) := by
      rw [prefix_succ]
      exact Nat.le_add_right _ _
    calc
      a n * (prefixSum a (n + 1) + prefixSum a n) ≤
          a n * (prefixSum a (n + 1) + prefixSum a (n + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)
      _ = 2 * (a n * prefixSum a (n + 1)) := by
        rw [Nat.mul_add]
        omega

/-- The same step bounds expressed without subtraction, for telescoping. -/
theorem square_step_add_bounds (a : Nat → Nat) (n : Nat) :
    prefixSum a n ^ 2 + a n * prefixSum a (n + 1) ≤ prefixSum a (n + 1) ^ 2 ∧
    prefixSum a (n + 1) ^ 2 ≤ prefixSum a n ^ 2 + 2 * (a n * prefixSum a (n + 1)) := by
  have hstep := square_step a n
  have hb := square_step_bounds a n
  omega

/-- A uniform lower bound on each weighted step gives a lower square bound
on every finite interval, including an empty interval. -/
theorem interval_square_lower (a : Nat → Nat) (start len L : Nat)
    (hl : ∀ i, i < len → L ≤ a (start + i) * prefixSum a (start + i + 1)) :
    prefixSum a start ^ 2 + L * len ≤ prefixSum a (start + len) ^ 2 := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hprevious := ih (fun i hi => hl i (Nat.lt_trans hi (Nat.lt_succ_self len)))
    have hlast := hl len (Nat.lt_succ_self len)
    have hstep := (square_step_add_bounds a (start + len)).1
    rw [Nat.mul_succ]
    simpa only [Nat.add_assoc] using
      (show prefixSum a start ^ 2 + (L * len + L) ≤
        prefixSum a (start + len + 1) ^ 2 by omega)

/-- A uniform upper bound on each weighted step gives an upper square bound
on every finite interval, without a positive-length assumption. -/
theorem interval_square_upper (a : Nat → Nat) (start len U : Nat)
    (hu : ∀ i, i < len → a (start + i) * prefixSum a (start + i + 1) ≤ U) :
    prefixSum a (start + len) ^ 2 ≤ prefixSum a start ^ 2 + 2 * U * len := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hprevious := ih (fun i hi => hu i (Nat.lt_trans hi (Nat.lt_succ_self len)))
    have hlast := hu len (Nat.lt_succ_self len)
    have hstep := (square_step_add_bounds a (start + len)).2
    rw [Nat.mul_succ]
    simpa only [Nat.add_assoc] using
      (show prefixSum a (start + len + 1) ^ 2 ≤
        prefixSum a start ^ 2 + (2 * U * len + 2 * U) by omega)

/-- Exact finite telescoping from two-sided per-step bounds. -/
theorem interval_square_bounds (a : Nat → Nat) (start len L U : Nat)
    (h : ∀ i, i < len →
      L ≤ a (start + i) * prefixSum a (start + i + 1) ∧
      a (start + i) * prefixSum a (start + i + 1) ≤ U) :
    prefixSum a start ^ 2 + L * len ≤ prefixSum a (start + len) ^ 2 ∧
    prefixSum a (start + len) ^ 2 ≤ prefixSum a start ^ 2 + 2 * U * len :=
  ⟨interval_square_lower a start len L (fun i hi => (h i hi).1),
   interval_square_upper a start len U (fun i hi => (h i hi).2)⟩

/-- Difference form of the finite bound, with natural subtraction justified
by the proved monotonicity of cumulative squares. -/
theorem interval_square_difference_bounds (a : Nat → Nat) (start len L U : Nat)
    (h : ∀ i, i < len →
      L ≤ a (start + i) * prefixSum a (start + i + 1) ∧
      a (start + i) * prefixSum a (start + i + 1) ≤ U) :
    L * len ≤ prefixSum a (start + len) ^ 2 - prefixSum a start ^ 2 ∧
    prefixSum a (start + len) ^ 2 - prefixSum a start ^ 2 ≤ 2 * U * len := by
  have hb := interval_square_bounds a start len L U h
  omega

end FiniteSquareTelescoping7759

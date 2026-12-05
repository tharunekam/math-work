module
prelude
public import Init.Omega
public import Init.ByCases
public import Init.BinderPredicates
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Basic

@[expose] public section
namespace FibonacciCover.LayerConductor

/-- Sum over the depths `0,...,n-1`. -/
def depthSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => depthSum f n + f n

private theorem sum_lower (f : Nat → Nat) (scale n : Nat)
    (lower : ∀ j, j < n → scale ≤ f j) : n * scale ≤ depthSum f n := by
  induction n with
  | zero => simp [depthSum]
  | succ n ih =>
    have first := ih (fun j hj => lower j (Nat.lt_succ_of_lt hj))
    have last := lower n (Nat.lt_succ_self n)
    simpa [depthSum, Nat.succ_mul] using Nat.add_le_add first last

private theorem telescope (h count : Nat → Nat) (q factor n : Nat)
    (step : ∀ j, j < n → q * h j = factor * count j + h (j + 1)) :
    q * depthSum h n + h 0 = factor * depthSum count n + depthSum h n + h n := by
  induction n with
  | zero => simp [depthSum]
  | succ n ih =>
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have next := step n (Nat.lt_succ_self n)
    simp only [depthSum, Nat.mul_add]
    omega

/-- A scaled geometric tail of one prime at depth `w`, with a two-point fibre. -/
def weight (q n j w : Nat) : Nat :=
  if j < w then 2 * q ^ (n - w + j) else 0

private theorem one_step (q n j w : Nat) (hw : w ≤ n) :
    q * weight q n j w = (if w = j + 1 then 2 * q ^ n else 0) + weight q n (j + 1) w := by
  by_cases a : j < w
  · by_cases b : w = j + 1
    · have no : ¬ j + 1 < w := by omega
      have exponent : (n - w + j).succ = n := by omega
      simp only [weight, if_pos a, if_pos b, if_neg no, Nat.add_zero]
      calc
        q * (2 * q ^ (n - w + j)) = 2 * (q ^ (n - w + j) * q) := by
          simp [Nat.mul_comm, Nat.mul_assoc]
        _ = 2 * q ^ n := by rw [← Nat.pow_succ, exponent]
    · have yes : j + 1 < w := by omega
      simp only [weight, if_pos a, if_neg b, if_pos yes, Nat.zero_add]
      rw [← Nat.add_assoc, Nat.pow_succ]
      simp [Nat.mul_comm, Nat.mul_assoc]
  · have no : ¬ j + 1 < w := by omega
    have ne : w ≠ j + 1 := by omega
    simp [weight, a, ne, no]

/-- Scaled total number of available points on depth `j`. -/
def mass (q n j : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => weight q n j w + mass q n j ws

/-- Number of primes spending their contribution precisely at depth `j+1`. -/
def endsAt (j : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => (if w = j + 1 then 1 else 0) + endsAt j ws

private theorem mass_step (q n j : Nat) (ws : List Nat)
    (bounds : ∀ w ∈ ws, w ≤ n) :
    q * mass q n j ws = (2 * q ^ n) * endsAt j ws + mass q n (j + 1) ws := by
  induction ws with
  | nil => simp [mass, endsAt]
  | cons w ws ih =>
    have one := one_step q n j w (bounds w (.head ws))
    have rest := ih (fun i hi => bounds i (.tail _ hi))
    simp only [mass, endsAt, Nat.mul_add, one, rest]
    by_cases h : w = j + 1 <;> simp [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem mass_last (q n : Nat) (ws : List Nat) (bounds : ∀ w ∈ ws, w ≤ n) :
    mass q n n ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have small : ¬ n < w := by have := bounds w (.head ws); omega
    simp [mass, weight, small, ih (fun i hi => bounds i (.tail _ hi))]

private theorem count_bound (ws : List Nat) (n : Nat) :
    depthSum (fun j => endsAt j ws) n ≤ ws.length := by
  induction ws with
  | nil => induction n with | zero => simp [depthSum] | succ n ih => simpa [depthSum, endsAt] using ih
  | cons w ws ih =>
    suffices extra : depthSum (fun j => endsAt j (w :: ws)) n ≤
        depthSum (fun j => endsAt j ws) n + (if 0 < w ∧ w ≤ n then 1 else 0) by
      simp only [List.length_cons]
      split at extra <;> omega
    clear ih
    induction n with
    | zero => simp [depthSum]
    | succ n ih =>
      change depthSum (fun j => endsAt j (w :: ws)) n +
          ((if w = n + 1 then 1 else 0) + endsAt n ws) ≤
          depthSum (fun j => endsAt j ws) n + endsAt n ws +
          (if 0 < w ∧ w ≤ n + 1 then 1 else 0)
      by_cases h : w = n + 1
      · have low : ¬ (0 < w ∧ w ≤ n) := by omega
        have high : 0 < w ∧ w ≤ n + 1 := by omega
        simp only [if_neg low] at ih
        simp only [if_pos h, if_pos high]
        omega
      · by_cases low : 0 < w ∧ w ≤ n
        · have high : 0 < w ∧ w ≤ n + 1 := by omega
          simp only [if_pos low] at ih
          simp only [if_neg h, if_pos high]
          omega
        · have high : ¬ (0 < w ∧ w ≤ n + 1) := by omega
          simp only [if_neg low] at ih
          simp only [if_neg high, if_neg h]
          omega

/-- If every geometric private-fibre bound covers the complete line, its total depth
    obeys the strict conductor inequality `(q-1)n < 2k`. -/
theorem weighted_depth (q n : Nat) (ws : List Nat) (base : 1 < q) (positive : 0 < n)
    (bounds : ∀ w ∈ ws, w ≤ n)
    (covers : ∀ j, j < n → q ^ n ≤ mass q n j ws) :
    (q - 1) * n + 1 ≤ 2 * ws.length := by
  let H := fun j => mass q n j ws
  let M := fun j => endsAt j ws
  let S := q ^ n
  have first : S ≤ H 0 := covers 0 positive
  have lower : n * S ≤ depthSum H n := sum_lower H S n covers
  have tel := telescope H M q (2 * S) n (fun j _ => mass_step q n j ws bounds)
  have last : H n = 0 := mass_last q n ws bounds
  rw [last, Nat.add_zero] at tel
  have rewriteQ : q = (q - 1) + 1 := by omega
  conv at tel => lhs; lhs; lhs; rw [rewriteQ]
  rw [Nat.add_mul, Nat.one_mul] at tel
  have identity : (q - 1) * depthSum H n + H 0 = (2 * S) * depthSum M n := by omega
  have cap : ((q - 1) * n + 1) * S ≤ (2 * depthSum M n) * S := calc
    ((q - 1) * n + 1) * S = (q - 1) * (n * S) + S := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    _ ≤ (q - 1) * depthSum H n + H 0 := Nat.add_le_add (Nat.mul_le_mul_left _ lower) first
    _ = (2 * S) * depthSum M n := identity
    _ = (2 * depthSum M n) * S := by simp [Nat.mul_assoc, Nat.mul_comm]
  have hs : 0 < S := Nat.pow_pos (by omega) (n := n)
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right cap hs) (Nat.mul_le_mul_left 2 (count_bound ws n))

#print axioms weighted_depth
end FibonacciCover.LayerConductor

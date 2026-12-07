prelude
import Init.Omega
import Init.Data.List.Nat.Sum
import Init.Data.List.Nat.Prod

namespace FourPointLines

theorem twice_mul_le_squares (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d a, Nat.two_mul]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d b, Nat.two_mul]
    omega

def squareSum (a : List Nat) : Nat := (a.map (fun x => x * x)).sum

/-- Integer threshold bound for restricted sums. -/
theorem restricted_sum_bound (r : List Nat) (t : Nat) :
    2 * (t * r.sum) ≤ squareSum r + r.length * (t * t) := by
  induction r with
  | nil => simp [squareSum]
  | cons a r ih =>
    have h := twice_mul_le_squares t a
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul,
      squareSum, List.map_cons] at ih ⊢
    omega

/-- Compare the mixed multiplicity product with the unmixed collision counts. -/
theorem mixed_difference_bound (r : List (Nat × Nat)) :
    2 * (r.map (fun p => p.1 * p.2)).sum ≤
      squareSum (r.map Prod.fst) + squareSum (r.map Prod.snd) := by
  induction r with
  | nil => simp [squareSum]
  | cons p r ih =>
    have h := twice_mul_le_squares p.1 p.2
    simp only [squareSum, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    omega

/-- Bound one side of a dense proper progression using its parallel fibers. -/
theorem side_bound {a length fibers density cap : Nat} (hf : 0 < fibers)
    (packing : a ≤ cap * fibers) (volume : length * fibers ≤ density * a) :
    length ≤ density * cap := by
  have h := Nat.le_trans volume (Nat.mul_le_mul_left density packing)
  rw [← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hf

theorem volume_bound (sides : List Nat) (b : Nat) (h : ∀ x ∈ sides, x ≤ b) :
    sides.prod ≤ b ^ sides.length := by
  induction sides with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simpa [Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul hx ht

/-- Combining all sides bounds a subset covered by a box of comparable size. -/
theorem progression_obstruction {a density cap : Nat} (sides : List Nat)
    (cover : a ≤ sides.prod)
    (perAxis : ∀ length ∈ sides, ∃ fibers : Nat, 0 < fibers ∧
      a ≤ cap * fibers ∧ length * fibers ≤ density * a) :
    a ≤ (density * cap) ^ sides.length := by
  apply Nat.le_trans cover (volume_bound sides _ ?_)
  intro length h
  obtain ⟨fibers, hf, packing, volume⟩ := perAxis length h
  exact side_bound hf packing volume

theorem scaled_sum (a : Nat) (xs : List Nat) :
    (xs.map (a * ·)).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, ih]

theorem scaled_squareSum (a : Nat) (xs : List Nat) :
    squareSum (xs.map (a * ·)) = (a * a) * squareSum xs := by
  induction xs with
  | nil => simp [squareSum]
  | cons x xs ih =>
    change (a * x) * (a * x) + squareSum (xs.map (a * ·)) =
      (a * a) * (x * x + squareSum xs)
    rw [ih, Nat.mul_add]
    simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Cauchy–Schwarz for counts, including an empty observation set. -/
theorem square_sum_le_length_mul_squareSum (xs : List Nat) :
    xs.sum * xs.sum ≤ xs.length * squareSum xs := by
  cases xs with
  | nil => simp [squareSum]
  | cons x xs =>
    let ys := x :: xs
    let n := ys.length
    let s := ys.sum
    have hn : 0 < n := by simp [n, ys]
    have h := restricted_sum_bound (ys.map (n * ·)) s
    rw [scaled_sum, scaled_squareSum, List.length_map] at h
    change 2 * (s * (n * s)) ≤ (n * n) * squareSum ys + n * (s * s) at h
    have eqLeft : s * (n * s) = n * (s * s) := by rw [Nat.mul_left_comm]
    rw [eqLeft, Nat.two_mul, Nat.mul_assoc] at h
    have cut : n * (s * s) ≤ n * (n * squareSum ys) := by omega
    exact Nat.le_of_mul_le_mul_left cut hn

/-- An incidence estimate from its output and difference multiplicity tables.
The comparison of energies is valid for arbitrary finite supports. -/
theorem affine_energy_bound (outputs : List Nat) (diffs : List (Nat × Nat)) (E : Nat)
    (inside : squareSum outputs ≤ (diffs.map (fun p => p.1 * p.2)).sum)
    (left : squareSum (diffs.map Prod.fst) = E)
    (right : squareSum (diffs.map Prod.snd) = E) :
    outputs.sum * outputs.sum ≤ outputs.length * E := by
  have h := mixed_difference_bound diffs
  rw [left, right] at h
  have hm : (diffs.map (fun p => p.1 * p.2)).sum ≤ E := by omega
  exact Nat.le_trans (square_sum_le_length_mul_squareSum outputs)
    (Nat.mul_le_mul_left _ (Nat.le_trans inside hm))

/-- A purely numerical obstruction to upgrading the pair identity and Melchior
inequality to little-o. These are feasible counts, without a geometric realization. -/
theorem numerical_obstruction (k : Nat) (positive : 0 < k) :
    let n := 14 * k + 1
    let m := k * n
    let two := m + 6
    let four := m - 1
    2 * two + 12 * four = n * (n - 1) ∧ 3 + four ≤ two ∧
    n * (n - 1) = 14 * four + 14 := by
  let n := 14 * k + 1
  have hn : 0 < n := by simp [n]
  have hm : 0 < k * n := Nat.mul_pos positive hn
  have hprev : n - 1 = 14 * k := by simp [n]
  change 2 * (k * n + 6) + 12 * (k * n - 1) = n * (n - 1) ∧
    3 + (k * n - 1) ≤ k * n + 6 ∧ n * (n - 1) = 14 * (k * n - 1) + 14
  rw [hprev, Nat.mul_left_comm n 14 k, Nat.mul_comm n k]
  omega

end FourPointLines

import BranchPathGain

/-! Rational bounds in cross-multiplied form. At starting vertices above one all denominators are positive.
Counting the first and last vertices includes a one-vertex path when the
list of edges is empty. -/
namespace BranchPathTail

open BranchPathGain

/-- Exact numerator and denominator of the sum of 1/(v+1) over visited vertices.
No gcd reduction is needed for comparisons. -/
def reciprocalSum (p : Nat) : List Step → Nat × Nat
  | [] => (1, p + 1)
  | s :: ss =>
    let tail := reciprocalSum (next s p) ss
    (tail.2 + (p + 1) * tail.1, (p + 1) * tail.2)

theorem reciprocal_den_pos (p : Nat) (ss : List Step) : 0 < (reciprocalSum p ss).2 := by
  induction ss generalizing p with
  | nil => exact Nat.succ_pos _
  | cons s ss ih => exact Nat.mul_pos (Nat.succ_pos _) (ih _)

/-- The full tail is strictly smaller than 2/(p−1), for arbitrary later side products. -/
theorem reciprocal_tail_lt (ss : List Step) {p : Nat} (hp : 1 < p) :
    (reciprocalSum p ss).1 * (p - 1) < 2 * (reciprocalSum p ss).2 := by
  induction ss generalizing p with
  | nil =>
    change 1 * (p - 1) < 2 * (p + 1)
    omega
  | cons s ss ih =>
    let q := next s p
    let a := (reciprocalSum q ss).1
    let b := (reciprocalSum q ss).2
    have growth : 2 * (p - 1) ≤ q - 1 := by
      simpa [endpoint, q] using suffix_doubling_lower [s] p
    have hq : 1 < q := by omega
    have tail : a * (q - 1) < 2 * b := ih hq
    have doubled : 2 * (a * (p - 1)) ≤ a * (q - 1) := by
      calc
        _ = a * (2 * (p - 1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ growth
    have half : a * (p - 1) < b := by omega
    change (b + (p + 1) * a) * (p - 1) < 2 * ((p + 1) * b)
    calc
      _ = b * (p - 1) + (p + 1) * (a * (p - 1)) := by rw [Nat.add_mul, Nat.mul_assoc]
      _ < b * (p + 1) + (p + 1) * b :=
        Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_lt_mul_of_pos_left half (Nat.succ_pos _))
      _ = _ := by rw [Nat.mul_comm b, Nat.two_mul]

/-- If p starts beyond rank H, the normalized sum (X−1) ∑ 1/(v+1) is
strictly below a single unit of weight 2^(−H). -/
theorem one_unit_tail (ss : List Step) {p X H : Nat} (hX : 1 < X)
    (hcut : 2 ^ (H + 1) * (X - 1) ≤ p - 1) :
    2 ^ H * (X - 1) * (reciprocalSum p ss).1 < (reciprocalSum p ss).2 := by
  have positive := Nat.mul_pos (Nat.two_pow_pos (H + 1)) (show 0 < X - 1 by omega)
  have hp : 1 < p := by omega
  let a := (reciprocalSum p ss).1
  let b := (reciprocalSum p ss).2
  have upper : a * (p - 1) < 2 * b := reciprocal_tail_lt ss hp
  have twice : 2 * (2 ^ H * (X - 1) * a) ≤ a * (p - 1) := by
    calc
      _ = a * (2 ^ (H + 1) * (X - 1)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hcut
  change 2 ^ H * (X - 1) * a < b
  omega

/-- The search cutoff applies at a branching edge and covers its entire continuation. -/
theorem one_unit_after_branch (s : Step) (ss : List Step) {X v u k H : Nat}
    (hX : 1 < X) (hrep : v + u = 2 ^ k * X) (hu : u < 2 ^ k)
    (hcut : 2 ^ (H + 1) ≤ multiplier s * (s.sideExcess + 1) * 2 ^ k) :
    2 ^ H * (X - 1) * (reciprocalSum (next s v) ss).1 < (reciprocalSum (next s v) ss).2 := by
  apply one_unit_tail ss hX
  simpa [endpoint] using endpoint_horizon_cutoff s [] (by omega : 0 < X) hrep hu hcut

/-- The product of one plus each visited vertex, including the last vertex. -/
def eulerNumerator (v : Nat) : List Step → Nat
  | [] => v + 1
  | s :: ss => (v + 1) * eulerNumerator (next s v) ss

/-- The product of the visited vertices, including the last vertex. -/
def eulerDenominator (v : Nat) : List Step → Nat
  | [] => v
  | s :: ss => v * eulerDenominator (next s v) ss

theorem euler_den_pos (ss : List Step) {p : Nat} (hp : 1 < p) : 0 < eulerDenominator p ss := by
  induction ss generalizing p with
  | nil => exact Nat.lt_trans (by decide : 0 < 1) hp
  | cons s ss ih =>
    have growth : 2 * (p - 1) ≤ next s p - 1 := by
      simpa [endpoint] using suffix_doubling_lower [s] p
    exact Nat.mul_pos (by omega) (ih (by omega))

private theorem euler_cross_step {p q : Nat} (hp : 1 < p)
    (hstep : 2 * (p - 1) ≤ q - 1) :
    (q + 1) * (p - 1) ≤ p * (q - 1) := by
  have expand : q + 1 = (q - 1) + 2 := by omega
  calc
    _ = (q - 1) * (p - 1) + 2 * (p - 1) := by rw [expand, Nat.add_mul]
    _ ≤ (q - 1) * (p - 1) + (q - 1) := Nat.add_le_add_left hstep _
    _ = p * (q - 1) := by
      rw [Nat.mul_comm (q - 1) (p - 1), ← Nat.succ_mul,
          show (p - 1).succ = p by omega]

/-- The Euler product of any nonempty finite chain of vertices beginning at
p is strictly less than (p+1)/(p-1) whenever p>1. -/
theorem euler_product_strict (ss : List Step) {p : Nat} (hp : 1 < p) :
    eulerNumerator p ss * (p - 1) < eulerDenominator p ss * (p + 1) := by
  induction ss generalizing p with
  | nil =>
    change (p + 1) * (p - 1) < p * (p + 1)
    rw [Nat.mul_comm p]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  | cons s ss ih =>
    let q := next s p
    let n := eulerNumerator q ss
    let d := eulerDenominator q ss
    have hstep : 2 * (p - 1) ≤ q - 1 := by
      simpa [endpoint] using suffix_doubling_lower [s] p
    have hq : 1 < q := by omega
    have hind : n * (q - 1) < d * (q + 1) := ih hq
    have hcancel : n * (p - 1) < d * p := by
      apply Nat.lt_of_mul_lt_mul_right (a := q - 1)
      calc
        n * (p - 1) * (q - 1) = n * (q - 1) * (p - 1) := by ac_rfl
        _ < d * (q + 1) * (p - 1) := Nat.mul_lt_mul_of_pos_right hind (by omega)
        _ = d * ((q + 1) * (p - 1)) := Nat.mul_assoc _ _ _
        _ ≤ d * (p * (q - 1)) := Nat.mul_le_mul_left _ (euler_cross_step hp hstep)
        _ = d * p * (q - 1) := (Nat.mul_assoc _ _ _).symm
    change ((p + 1) * n) * (p - 1) < (p * d) * (p + 1)
    calc
      _ = (p + 1) * (n * (p - 1)) := Nat.mul_assoc _ _ _
      _ < (p + 1) * (d * p) := Nat.mul_lt_mul_of_pos_left hcancel (by omega)
      _ = _ := by ac_rfl

/-- The cross-multiplied non-strict bound also holds at 0 and 1. -/
theorem euler_product_le (ss : List Step) (p : Nat) :
    eulerNumerator p ss * (p - 1) ≤ eulerDenominator p ss * (p + 1) := by
  by_cases hp : 1 < p
  · exact Nat.le_of_lt (euler_product_strict ss hp)
  · simp [show p - 1 = 0 by omega]

end BranchPathTail

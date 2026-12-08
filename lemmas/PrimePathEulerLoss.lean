import BranchPathTail
import BranchMultiplierInterval

/-! Retain the Euler-product loss at any marked edge of a supplier path.
Products include both endpoints. All ratios below are cross-multiplied. -/
namespace PrimePathEulerLoss

open BranchPathGain BranchPathTail BranchMultiplierInterval

private theorem successor_growth (s : Step) (p : Nat) :
    2 * (p - 1) ≤ next s p - 1 := by
  simpa [endpoint] using suffix_doubling_lower [s] p

private theorem endpoint_gt_one (pre : List Step) {p : Nat} (hp : 1 < p) :
    1 < endpoint p pre := by
  induction pre generalizing p with
  | nil => exact hp
  | cons s pre ih =>
    have h := successor_growth s p
    exact ih (by omega)

/-- Comparing adjacent rational bounds needs only this linear growth inequality. -/
private theorem cross_step {p q : Nat} (hp : 1 < p) (hg : 2 * (p - 1) ≤ q - 1) :
    (q + 1) * (p - 1) ≤ p * (q - 1) := by
  have hq : 1 < q := by omega
  calc
    _ = (q - 1) * (p - 1) + 2 * (p - 1) := by
      rw [← Nat.add_mul, show q - 1 + 2 = q + 1 by omega]
    _ ≤ (q - 1) * (p - 1) + (q - 1) := Nat.add_le_add_left hg _
    _ = _ := by
      rw [Nat.mul_comm (q - 1), ← Nat.succ_mul, show (p - 1).succ = p by omega]

private theorem transfer {n d u v a b : Nat} (h : n * v < d * u)
    (ha : 0 < a) (hc : u * a ≤ b * v) : n * a < d * b := by
  apply Nat.lt_of_mul_lt_mul_right (a := v)
  calc
    _ = (n * v) * a := by ac_rfl
    _ < (d * u) * a := Nat.mul_lt_mul_of_pos_right h ha
    _ = d * (u * a) := Nat.mul_assoc _ _ _
    _ ≤ d * (b * v) := Nat.mul_le_mul_left _ hc
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- A bound on the normalized product at an intermediate vertex pulls back over any prefix. -/
theorem prefix_bound (pre tail : List Step) {p A B : Nat} (hp : 1 < p)
    (ht : eulerNumerator (endpoint p pre) tail * (endpoint p pre - 1) * B <
      eulerDenominator (endpoint p pre) tail * (endpoint p pre + 1) * A) :
    eulerNumerator p (pre ++ tail) * (p - 1) * B <
      eulerDenominator p (pre ++ tail) * (p + 1) * A := by
  induction pre generalizing p with
  | nil => exact ht
  | cons s pre ih =>
    let q := next s p
    let n := eulerNumerator q (pre ++ tail)
    let d := eulerDenominator q (pre ++ tail)
    have hg : 2 * (p - 1) ≤ q - 1 := successor_growth s p
    have hq : 1 < q := by omega
    have h : n * (q - 1) * B < d * (q + 1) * A := ih hq ht
    have h' : (n * B) * (q - 1) < (d * A) * (q + 1) := by
      calc
        _ = n * (q - 1) * B := by ac_rfl
        _ < _ := h
        _ = _ := by ac_rfl
    have hcross := transfer h' (show 0 < p - 1 by omega) (cross_step hp hg)
    change ((p + 1) * n) * (p - 1) * B < (p * d) * (p + 1) * A
    calc
      _ = (p + 1) * ((n * B) * (p - 1)) := by ac_rfl
      _ < (p + 1) * ((d * A) * p) := Nat.mul_lt_mul_of_pos_left hcross (by omega)
      _ = _ := by ac_rfl

/-- For a marked edge x → q, retain its exact factor (x−1)(q+1)/(x(q−1))
in the global envelope (p+1)/(p−1), even with arbitrary other edges. -/
theorem marked_loss (pre : List Step) (s : Step) (tail : List Step) {p : Nat} (hp : 1 < p) :
    let x := endpoint p pre
    let q := next s x
    eulerNumerator p (pre ++ s :: tail) * (p - 1) * (x * (q - 1)) <
      eulerDenominator p (pre ++ s :: tail) * (p + 1) * ((x - 1) * (q + 1)) := by
  let x := endpoint p pre
  let q := next s x
  have hx : 1 < x := endpoint_gt_one pre hp
  have hg : 2 * (x - 1) ≤ q - 1 := successor_growth s x
  have hq : 1 < q := by omega
  apply prefix_bound pre (s :: tail) hp
  let n := eulerNumerator q tail
  let d := eulerDenominator q tail
  have h : n * (q - 1) < d * (q + 1) := euler_product_strict tail hq
  have pos : 0 < (x + 1) * (x - 1) * x :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  change ((x + 1) * n) * (x - 1) * (x * (q - 1)) <
    (x * d) * (x + 1) * ((x - 1) * (q + 1))
  calc
    _ = ((x + 1) * (x - 1) * x) * (n * (q - 1)) := by ac_rfl
    _ < ((x + 1) * (x - 1) * x) * (d * (q + 1)) := Nat.mul_lt_mul_of_pos_left h pos
    _ = _ := by ac_rfl

/-- Every edge of factor at least four reduces the global Euler envelope by
the explicit factor (2x−2)/(2x−1), where x is the vertex before the edge. -/
theorem uniform_loss (pre : List Step) (s : Step) (tail : List Step) {p : Nat} (hp : 1 < p)
    (hs : 4 ≤ factor s) :
    let x := endpoint p pre
    eulerNumerator p (pre ++ s :: tail) * (p - 1) * (2 * x - 1) <
      eulerDenominator p (pre ++ s :: tail) * (p + 1) * (2 * x - 2) := by
  let x := endpoint p pre
  let q := next s x
  have hx : 1 < x := endpoint_gt_one pre hp
  have hfour := Nat.mul_le_mul_right x hs
  change 4 * x ≤ factor s * x at hfour
  have hg : 2 * (2 * x - 1) ≤ q - 1 := by
    change 2 * (2 * x - 1) ≤ factor s * x - 1 - 1
    omega
  have hq : 1 < q := by omega
  apply prefix_bound pre (s :: tail) hp
  let n := eulerNumerator q tail
  let d := eulerDenominator q tail
  have h : n * (q - 1) < d * (q + 1) := euler_product_strict tail hq
  have hcross := transfer h (show 0 < 2 * x - 1 by omega)
    (cross_step (show 1 < 2 * x by omega) hg)
  have pos : 0 < (x + 1) * (x - 1) := Nat.mul_pos (by omega) (by omega)
  change ((x + 1) * n) * (x - 1) * (2 * x - 1) < (x * d) * (x + 1) * (2 * x - 2)
  calc
    _ = ((x + 1) * (x - 1)) * (n * (2 * x - 1)) := by ac_rfl
    _ < ((x + 1) * (x - 1)) * (d * (2 * x)) := Nat.mul_lt_mul_of_pos_left hcross pos
    _ = _ := by rw [show 2 * x - 2 = 2 * (x - 1) by omega]; ac_rfl

end PrimePathEulerLoss

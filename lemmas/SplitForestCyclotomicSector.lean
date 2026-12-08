import SplitForestCyclotomicCoefficient
import SplitForestSectorPositivity
import SplitForestBound

/-!
# Valuation deficits of actual cyclotomic root sectors

The real cyclotomic upper estimate also bounds the absolute integer evaluation.
Cancellation of the actual supplier product then gives a positive valuation deficit,
and strict increase of the Euler factors yields the dyadic gap for small deficits.
-/

namespace Erdos1052.SplitForestDyadic

open Polynomial

theorem cyclotomicIntegerUpper {A j L : Nat} (big : 1 < A) (degree : j.totient ≤ L) (size : L ≤ A) :
    (A - L) * ((cyclotomic j ℤ).eval (A : ℤ)).natAbs ≤ A * A ^ j.totient := by
  have cmp := (cyclotomicCoefficientBounds big degree size).2
  have bridge : (((cyclotomic j ℤ).eval (A : ℤ) : ℤ) : ℝ) = (cyclotomic j ℝ).eval (A : ℝ) := by
    simpa using (cyclotomic.eval_apply (A : ℤ) j (algebraMap ℤ ℝ)).symm
  have value : (((cyclotomic j ℤ).eval (A : ℤ)).natAbs : ℝ) = (cyclotomic j ℝ).eval (A : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, bridge, abs_of_nonneg (cyclotomic_nonneg j (by exact_mod_cast big.le))]
  rw [← value, pow_succ, mul_comm ((A : ℝ) ^ j.totient)] at cmp
  exact_mod_cast cmp

private theorem nonemptyEuler {xs : List Nat} (nonempty : xs ≠ []) (pos : ∀ p ∈ xs, 0 < p) :
    xs.prod < eulerNum xs := by
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons p ps =>
    have tp : 0 < ps.prod := List.prod_pos_iff_forall_pos_nat.mpr
      (fun q h => pos q (List.mem_cons_of_mem _ h))
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) tp)
      (Nat.mul_le_mul_left (p + 1) (eulerLower ps))

private theorem scaledImprovement {B V m h R E D : Nat} (pos : 0 < R) (increase : D < E)
    (room : V ≤ m) (cancel : 2 ^ B * 53 ^ V * D = R * E) :
    (2 ^ h * R) * 53 ^ (m - V) < 53 ^ m * 2 ^ (B + h) := by
  have join : 53 ^ (m - V) * 53 ^ V = 53 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel room]
  apply Nat.lt_of_mul_lt_mul_right (a := D)
  calc
    _ < (2 ^ h * R * 53 ^ (m - V)) * E := Nat.mul_lt_mul_of_pos_left increase
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) pos) (Nat.pow_pos (by decide)))
    _ = (2 ^ h * 53 ^ (m - V)) * (R * E) := by ac_rfl
    _ = (2 ^ h * 53 ^ (m - V)) * (2 ^ B * 53 ^ V * D) := by rw [cancel]
    _ = _ := by rw [← join, Nat.pow_add 2 B h]; ring

/-- For the actual (possibly halved) cyclotomic root product, every nonempty
ordinary sector has a positive deficit. A small deficit gives a strict power gap. -/
theorem cyclotomicSectorDeficit {bin val : Nat → Nat} (F : OrdinaryForest bin val)
    {k j h : Nat} (level : 3 ≤ k) (index : 1 < j) (degree : j.totient ≤ 1000)
    (nonempty : F.vertices ≠ []) (ordinary : ∀ p ∈ F.vertices, 3 ≤ p)
    (root : 2 ^ h * F.roots.prod = ((cyclotomic j ℤ).eval ((53 ^ k : Nat) : ℤ)).natAbs) :
    let m := k * j.totient
    let V := (F.vertices.map val).sum
    let B := (F.vertices.map bin).sum
    V < m ∧ (m - V + 3 ≤ k → 53 ^ (m - V) < 2 ^ (B + h)) := by
  let m := k * j.totient
  let V := (F.vertices.map val).sum
  let B := (F.vertices.map bin).sum
  have Ahi : 3000 < 53 ^ k := Nat.lt_of_lt_of_le (by decide : 3000 < 53 ^ 3)
    (Nat.pow_le_pow_right (by decide) level)
  have cap := cyclotomicIntegerUpper (by omega : 1 < 53 ^ k) degree (by omega : 1000 ≤ 53 ^ k)
  rw [← root, ← Nat.pow_mul] at cap
  have half := coefficientBelowThreeHalves (F := 2 ^ h * F.roots.prod) (T := 53 ^ m)
    (by omega : 3 * 1000 < 53 ^ k) (Nat.pow_pos (by decide)) cap
  have bound : F.roots.prod ≤ 2 ^ h * F.roots.prod := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right F.roots.prod (Nat.one_le_pow h 2 (by decide))
  have room : V < m := ordinarySectorPositiveDeficit nonempty ordinary F.evenFactor F.supplied
    F.factor (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound) half)
  refine ⟨room, ?_⟩
  intro small
  have rpos : 0 < F.roots.prod := List.prod_pos_iff_forall_pos_nat.mpr
    (fun p hp => F.positive p (F.supplied.mem_iff.mpr (List.mem_append_left _ hp)))
  have increase := scaledImprovement (h := h) rpos (nonemptyEuler nonempty F.positive)
    room.le (forestCancellation F.supplied F.factor)
  rw [root, Nat.pow_mul] at increase
  have bpos : 0 < B := by
    cases eq : F.vertices with
    | nil => exact False.elim (nonempty eq)
    | cons p ps =>
      have hb := F.evenFactor p (by simp [eq])
      change 0 < (F.vertices.map bin).sum
      rw [eq, List.map_cons, List.sum_cons]
      omega
  exact actualCyclotomicGap small (by omega : 0 < B + h) index degree increase

end Erdos1052.SplitForestDyadic

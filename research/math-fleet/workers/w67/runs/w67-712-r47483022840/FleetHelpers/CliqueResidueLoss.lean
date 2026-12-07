import Mathlib

namespace FleetHelpers.CliqueResidueLoss

def cost (r n : ℕ) : ℤ :=
  ((n % r : ℕ) : ℤ) * ((r : ℤ) - ((n % r : ℕ) : ℤ))

theorem cost_subadditive (r a b : ℕ) (hr : 0 < r) :
    cost r (a + b) ≤ cost r a + cost r b := by
  let x := a % r
  let y := b % r
  have hx : x < r := Nat.mod_lt _ hr
  have hy : y < r := Nat.mod_lt _ hr
  have eq : (a+b)%r = (x+y)%r := Nat.add_mod _ _ _
  change (((a+b)%r : ℕ) : ℤ) * ((r : ℤ) - (((a+b)%r : ℕ) : ℤ)) ≤
    (x : ℤ)*((r : ℤ)-x) + (y : ℤ)*((r : ℤ)-y)
  rw [eq]
  by_cases small : x+y < r
  · rw [Nat.mod_eq_of_lt small]
    push_cast
    nlinarith [mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg y)]
  · have big : r ≤ x+y := by omega
    have rest : x+y-r < r := by omega
    rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt rest, Nat.cast_sub big]
    push_cast
    have px : (0 : ℤ) ≤ (r : ℤ)-x := by omega
    have py : (0 : ℤ) ≤ (r : ℤ)-y := by omega
    nlinarith [mul_nonneg px py]

theorem cost_sum {ι : Type*} (I : Finset ι) (a : ι → ℕ) (r : ℕ) (hr : 0 < r) :
    cost r (∑ i ∈ I, a i) ≤ ∑ i ∈ I, cost r (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [cost]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (cost_subadditive r (a i) _ hr).trans (add_le_add_left ih _)

theorem local_cost {r a : ℕ} (ha : a ≤ r) :
    cost r a = (a : ℤ) * ((r : ℤ) - a) := by
  rcases lt_or_eq_of_le ha with h | h
  · simp [cost, Nat.mod_eq_of_lt h]
  · simp [cost, h]

theorem obstruction_residue {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    (r : ℕ) (hr : 0 < r) (cap : ∀ i ∈ I, a i ≤ r) :
    cost r (∑ i ∈ I, a i) ≤ ∑ i ∈ I, (a i : ℤ) * ((r : ℤ) - a i) := by
  calc
    _ ≤ ∑ i ∈ I, cost r (a i) := cost_sum I a r hr
    _ = _ := Finset.sum_congr rfl (fun i hi => local_cost (cap i hi))

end FleetHelpers.CliqueResidueLoss

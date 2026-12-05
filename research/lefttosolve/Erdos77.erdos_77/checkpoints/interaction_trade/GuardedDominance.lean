import InteractionRankBridge
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77GuardedDominance

open Erdos77AbstractIsolation Erdos77InteractionRankBridge
open scoped BigOperators

variable {n : ℕ}

/-- The intended guard bits are strictly cheaper than any other feasible guard
pattern. Costs in different rows may be chosen independently. -/
def OptimalGuards (guard : Fin n → Bool → Bool → Bool → Bool → ℝ) : Prop :=
  ∀ i y z t s, (y = true ∨ t = true) → (z = true ∨ s = true) →
    (y = false ∧ z = false ∧ t = true ∧ s = true) ∨
    guard i false false true true < guard i y z t s

/-- Positive additive prices 2, 2, 1, 1 for the guard pairs y, z, t, s. -/
noncomputable def additiveGuard (_ : Fin n) (y z t s : Bool) : ℝ :=
  (if y then 2 else 0) + (if z then 2 else 0) +
    (if t then 1 else 0) + (if s then 1 else 0)

theorem additiveGuard_optimal : OptimalGuards (additiveGuard (n := n)) := by
  intro i y z t s hyt hzs
  cases y <;> cases z <;> cases t <;> cases s <;> norm_num [additiveGuard] at *

theorem row_eq_keep_or_cost_lt (W : Matrix (Fin n) (Fin n) ℝ)
    (guard : Fin n → Bool → Bool → Bool → Bool → ℝ) (hg : OptimalGuards guard)
    (hn : ∀ i j, 0 ≤ W i j) (hd : ∀ i, (∑ j ∈ Finset.univ.erase i, W i j) < W i i)
    (i : Fin n) (x : Row (Off i)) (hx : hits x) :
    x = keep (Off i) ∨ realRowCost W guard i (keep (Off i)) < realRowCost W guard i x := by
  obtain ⟨d, off, y, z, t, s⟩ := x
  obtain ⟨hdo, hyt, hzs⟩ := hx
  have g := hg i y z t s hyt hzs
  cases d with
  | false =>
    have hoff : off = fun _ => true := by
      funext j
      exact (hdo j).resolve_left (by change false ≠ true; decide)
    subst off
    rcases g with ⟨rfl, rfl, rfl, rfl⟩ | hlt
    · exact Or.inl rfl
    · right
      simpa [realRowCost, keep] using add_lt_add_right hlt (∑ j : Off i, W i j)
  | true =>
    right
    have gle : guard i false false true true ≤ guard i y z t s := by
      rcases g with ⟨rfl, rfl, rfl, rfl⟩ | hlt
      · exact le_rfl
      · exact hlt.le
    have hoff : 0 ≤ ∑ j : Off i, if off j then W i j else 0 :=
      Finset.sum_nonneg (fun j _ => by split <;> first | exact hn i j | exact le_rfl)
    have hsum : (∑ j : Off i, W i j) < W i i := by
      simpa only [Off, Finset.sum_coe_sort] using hd i
    have hmain := hsum.trans_le (le_add_of_nonneg_right hoff)
    simpa [realRowCost, keep] using add_lt_add_of_le_of_lt gle hmain

/-- Every feasible assignment other than all-keep has strictly greater total
cost. The proof covers arbitrary finite order, including an empty index type. -/
theorem unique_global_minimum (W : Matrix (Fin n) (Fin n) ℝ)
    (guard : Fin n → Bool → Bool → Bool → Bool → ℝ) (hg : OptimalGuards guard)
    (hn : ∀ i j, 0 ≤ W i j) (hd : ∀ i, (∑ j ∈ Finset.univ.erase i, W i j) < W i i)
    (x : (i : Fin n) → Row (Off i)) (hx : ∀ i, hits (x i))
    (hne : x ≠ fun i => keep (Off i)) :
    (∑ i, realRowCost W guard i (keep (Off i))) < ∑ i, realRowCost W guard i (x i) := by
  classical
  have alt (i : Fin n) := row_eq_keep_or_cost_lt W guard hg hn hd i (x i) (hx i)
  obtain ⟨j, hj⟩ : ∃ i, x i ≠ keep (Off i) := by
    by_contra h
    apply hne
    funext i
    exact Classical.byContradiction (fun hx' => h ⟨i, hx'⟩)
  apply Finset.sum_lt_sum _ ⟨j, Finset.mem_univ j, (alt j).resolve_left hj⟩
  intro i _
  rcases alt i with heq | hlt
  · rw [heq]
  · exact hlt.le

/-- With explicit positive additive guard prices, strict row dominance is
equivalent to the all-keep assignment being the unique feasible minimum. -/
theorem dominance_iff_unique_minimum (W : Matrix (Fin n) (Fin n) ℝ)
    (hn : ∀ i j, 0 ≤ W i j) :
    (∀ i, (∑ j ∈ Finset.univ.erase i, W i j) < W i i) ↔
    (∀ x : (i : Fin n) → Row (Off i), (∀ i, hits (x i)) →
      x ≠ (fun i => keep (Off i)) →
      (∑ i, realRowCost W additiveGuard i (keep (Off i))) <
        ∑ i, realRowCost W additiveGuard i (x i)) := by
  constructor
  · exact fun h => unique_global_minimum W additiveGuard additiveGuard_optimal hn h
  · intro h
    apply dominance_of_global_isolation W additiveGuard
    intro x hx hbad
    apply h x hx
    intro heq
    obtain ⟨i, hi⟩ := hbad
    apply hi
    rw [heq]
    exact (keep_hits_and_safe (Off i)).2

end Erdos77GuardedDominance

#print axioms Erdos77GuardedDominance.additiveGuard_optimal
#print axioms Erdos77GuardedDominance.row_eq_keep_or_cost_lt
#print axioms Erdos77GuardedDominance.unique_global_minimum
#print axioms Erdos77GuardedDominance.dominance_iff_unique_minimum

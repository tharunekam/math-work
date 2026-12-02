import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace A070251

/-- The integers in [1,n] that have a nontrivial common divisor with n but do not divide n. -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n)

/-- The unrelated-factorial number from OEIS A070251. -/
def a (n : ℕ) : ℕ := ∏ k ∈ S n, k

theorem mem_S {k n : ℕ} :
    k ∈ S n ↔ (1 ≤ k ∧ k ≤ n) ∧ 1 < k.gcd n ∧ ¬ k ∣ n := by
  simp only [S, Finset.mem_filter, Finset.mem_Icc]

theorem factor_dvd {n x : ℕ} (hx : x ∈ S n) : x ∣ a n :=
  Finset.dvd_prod_of_mem (fun i => i) hx

theorem two_factors_dvd {n x y : ℕ} (hx : x ∈ S n) (hy : y ∈ S n) (hne : x ≠ y) :
    x * y ∣ a n := by
  have hsub : ({x, y} : Finset ℕ) ⊆ S n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  simpa [a, hne] using Finset.prod_dvd_prod_of_subset {x, y} (S n) (fun i => i) hsub

/-- Such an x lies above n/2, so the only multiple of x at most n is x itself. -/
theorem mem_of_large_factor {n x d : ℕ} (hd : 2 ≤ d) (hn : d ∣ n) (hx : d ∣ x)
    (hxn : x < n) (h2 : n < 2 * x) : x ∈ S n := by
  have hxpos : 0 < x := by omega
  refine mem_S.mpr ⟨⟨hxpos, hxn.le⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : 1 < d) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hxpos)
      (Nat.dvd_gcd hx hn))
  · rintro ⟨c, hc⟩
    have hlarge : 2 ≤ c := by
      by_contra! h
      interval_cases c <;> simp_all
    exact (not_le.mpr h2) (by simpa [hc, Nat.mul_comm] using Nat.mul_le_mul_left x hlarge)

end A070251

import W863Avoidance
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # A finite search bound for simultaneous polynomial avoidance -/

namespace W863FiniteGrid

open W863Avoidance
open scoped BigOperators

/-- A grid with more entries per coordinate than the total degree detects a
nonzero polynomial. The estimate also covers zero variables and constants. -/
theorem nonzero_on_fin_grid {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0)
    (grid : Finset ℂ) (size : p.totalDegree < grid.card) :
    ∃ u : Fin n → ℂ, (∀ i, u i ∈ grid) ∧ MvPolynomial.eval u p ≠ 0 := by
  classical
  by_contra! allzero
  let box := Fintype.piFinset (fun _ : Fin n => grid)
  have full : box.filter (fun u => MvPolynomial.eval u p = 0) = box :=
    Finset.filter_eq_self.mpr (fun u hu => allzero u (Fintype.mem_piFinset.mp hu))
  have box_card : box.card = grid.card ^ n := Fintype.card_piFinset_const grid n
  have estimate := MvPolynomial.schwartz_zippel_totalDegree hp grid
  change ((box.filter (fun u => MvPolynomial.eval u p = 0)).card : ℚ≥0) /
      ((grid.card : ℚ≥0) ^ n) ≤ (p.totalDegree : ℚ≥0) / grid.card at estimate
  have positive : 0 < (grid.card : ℚ≥0) := by exact_mod_cast (Nat.zero_lt_of_lt size)
  have deg : (p.totalDegree : ℚ≥0) < grid.card := by exact_mod_cast size
  rw [full, box_card, Nat.cast_pow, div_self (pow_ne_zero n positive.ne')] at estimate
  exact (not_lt_of_ge estimate) ((div_lt_one positive).mpr deg)

/-- The coordinates may use any finite indexing type. -/
theorem nonzero_on_grid {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) (hp : p ≠ 0)
    (grid : Finset ℂ) (size : p.totalDegree < grid.card) :
    ∃ u : σ → ℂ, (∀ i, u i ∈ grid) ∧ MvPolynomial.eval u p ≠ 0 := by
  classical
  let e := Fintype.equivFin σ
  have nonzero : MvPolynomial.rename e p ≠ 0 :=
    fun zero => hp ((MvPolynomial.rename_eq_zero_iff_of_injective p e.injective).mp zero)
  obtain ⟨u, hu, value⟩ := nonzero_on_fin_grid (MvPolynomial.rename e p) nonzero grid
    ((MvPolynomial.totalDegree_rename_le e p).trans_lt size)
  exact ⟨u ∘ e, fun i => hu (e i), by simpa only [MvPolynomial.eval_rename] using value⟩

/-- One common point in a prescribed finite grid detects every polynomial.
The degree threshold is for their product. -/
theorem common_nonzero_on_grid {σ ι : Type*} [Fintype σ] (s : Finset ι)
    (p : ι → MvPolynomial σ ℂ) (good : ∀ i ∈ s, p i ≠ 0) (grid : Finset ℂ)
    (size : (∏ i ∈ s, p i).totalDegree < grid.card) :
    ∃ u : σ → ℂ, (∀ j, u j ∈ grid) ∧ ∀ i ∈ s, MvPolynomial.eval u (p i) ≠ 0 := by
  classical
  obtain ⟨u, mem, nonzero⟩ := nonzero_on_grid (∏ i ∈ s, p i)
    (Finset.prod_ne_zero_iff.mpr good) grid size
  rw [MvPolynomial.eval_prod] at nonzero
  exact ⟨u, mem, Finset.prod_ne_zero_iff.mp nonzero⟩

/-- Finite-grid version of the common hyperplane tuple for registered supports. -/
theorem common_hyperplanes_on_grid {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (OMA.S_wp_hodge_conjecture.HSpace n))
    (p : ι → MvPolynomial (Coeffs n k) ℂ) (good : ∀ i ∈ s, p i ≠ 0)
    (cert : ∀ i ∈ s, ∀ u : Coeffs n k → ℂ, MvPolynomial.eval u (p i) ≠ 0 → Avoids (Y i) u)
    (grid : Finset ℂ) (size : (∏ i ∈ s, p i).totalDegree < grid.card) :
    ∃ u : Coeffs n k → ℂ, (∀ j, u j ∈ grid) ∧ ∀ i ∈ s, Avoids (Y i) u := by
  obtain ⟨u, mem, nonzero⟩ := common_nonzero_on_grid s p good grid size
  exact ⟨u, mem, fun i hi => cert i hi u (nonzero i hi)⟩

end W863FiniteGrid

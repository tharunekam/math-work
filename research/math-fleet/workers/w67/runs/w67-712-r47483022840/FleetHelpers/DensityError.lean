import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FleetHelpers.BlowupDensity
import FleetHelpers.MissingDensity

namespace FleetHelpers.Erdos712

open Finset

/-- Counting collisions bounds the difference between sampling with and without replacement. -/
theorem falling_factorial_collision_bound (m r : ℕ) (hrm : r ≤ m) :
    m * m ^ r ≤ m * m.descFactorial r + r.choose 2 * m ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hle : r ≤ m := by omega
    have hbin : (r + 1).choose 2 = r + r.choose 2 := by
      simpa using Nat.choose_succ_succ r 1
    have hsplit : (m-r) * m.descFactorial r + r * m.descFactorial r = m * m.descFactorial r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    rw [Nat.descFactorial_succ, pow_succ, hbin]
    have hstep := Nat.mul_le_mul_left m (ih hle)
    have hrest := Nat.mul_le_mul_left (m*r) (Nat.descFactorial_le_pow m r)
    have hsplit' := congrArg (fun a : ℕ => m*a) hsplit
    nlinarith only [hstep, hrest, hsplit']

/-- Regardless of the forbidden clique, all edges belong to the complete uniform family. -/
theorem extremal_le_choose (n r k : ℕ) : Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  have hsub := mem_powerset.mp hH.1
  simpa using card_le_card hsub

/-- A finite upper estimate differs from the Turán density by at most choose(r,2)/m.
The bound gives explicit control of convergence without identifying the limiting value. -/
theorem density_error_le {m r k : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k) (hrm : r ≤ m)
    (hd : HasDensity k r d) :
    0 ≤ edgeDensity m k r - d ∧ edgeDensity m k r - d ≤ (r.choose 2 : ℝ) / (m : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hM : 0 < (m : ℝ)^r := pow_pos hm _
  have hc : (0 : ℝ) < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  have hcount : (Hypergraph.cliqueExtremalNumber m r k : ℝ) ≤ (m.choose r : ℝ) := by
    exact_mod_cast extremal_le_choose m r k
  have hupper : edgeDensity m k r ≤ 1 := by
    apply (div_le_iff₀ hc).2
    simpa using hcount
  let P : ℝ := m.descFactorial r
  let M : ℝ := (m : ℝ)^r
  have hp : P ≤ M := by
    dsimp only [P, M]
    exact_mod_cast Nat.descFactorial_le_pow m r
  have hloss : 0 ≤ 1 - P/M := sub_nonneg.mpr ((div_le_one hM).2 hp)
  have hlower : (P/M) * edgeDensity m k r ≤ d := by
    have heq : (P/M) * edgeDensity m k r =
        (r.factorial : ℝ) * (Hypergraph.cliqueExtremalNumber m r k : ℝ) / M := by
      dsimp only [P, M, edgeDensity]
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp [hc.ne', hM.ne']
    rw [heq]
    exact FleetHelpers.extremalDensity_le_of_tendsto m hr hrk hd
  have hcoll : (m : ℝ)*M ≤ (m : ℝ)*P + (r.choose 2 : ℝ)*M := by
    dsimp only [P, M]
    exact_mod_cast falling_factorial_collision_bound m r hrm
  have herr : 1 - P/M ≤ (r.choose 2 : ℝ)/(m : ℝ) := by
    have hrewrite : 1 - P/M = (M-P)/M := by rw [sub_div, div_self hM.ne']
    rw [hrewrite, div_le_div_iff₀ hM hm]
    rw [sub_mul, mul_comm M (m : ℝ), mul_comm P (m : ℝ)]
    linarith only [hcoll]
  refine ⟨sub_nonneg.mpr (density_le_finite hrm hd), ?_⟩
  calc
    edgeDensity m k r - d ≤ edgeDensity m k r * (1 - P/M) := by nlinarith only [hlower]
    _ ≤ 1 * (1 - P/M) := mul_le_mul_of_nonneg_right hupper hloss
    _ ≤ _ := by simpa using herr

end FleetHelpers.Erdos712

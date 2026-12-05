import FleetHelpers.ResidueCoverCount
import FleetHelpers.MissingDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace FleetHelpers.ResidueCover

open Filter FleetHelpers.Erdos712
open scoped Topology

/-- Modular colours give an explicit density bound that is simultaneous for
every forbidden clique size strictly greater than the uniformity. -/
theorem density_lower {q r k : ℕ} {d : ℝ} (hq : 0 < q) (hrk : r < k) (hd : HasDensity k r d) :
    1-1/(q : ℝ)-(q : ℝ)*(((q : ℝ)-1)/(q : ℝ))^r ≤ d := by
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  have scale : (q : ℝ)^(r+1)*(1-1/(q : ℝ)-(q : ℝ)*(((q : ℝ)-1)/(q : ℝ))^r) =
      (q : ℝ)^(r+1)-((q : ℝ)^r+(q : ℝ)^2*((q : ℝ)-1)^r) := by
    rw [div_pow,pow_succ]
    field_simp [qp.ne']
    ring
  apply le_density_of_finite_counts hd
  apply Eventually.of_forall
  intro n
  have count : (q : ℝ)^(r+1)*(n.choose r : ℝ) ≤
      (q : ℝ)^(r+1)*(Hypergraph.cliqueExtremalNumber n r k : ℝ) +
      ((q : ℝ)^r+(q : ℝ)^2*((q-1 : ℕ) : ℝ)^r)*(n.choose r : ℝ) := by
    exact_mod_cast finite n r q k hq hrk
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at count
  have scaled :
      (q : ℝ)^(r+1)*((1-1/(q : ℝ)-(q : ℝ)*(((q : ℝ)-1)/(q : ℝ))^r)*(n.choose r : ℝ)) ≤
      (q : ℝ)^(r+1)*(Hypergraph.cliqueExtremalNumber n r k : ℝ) := by
    rw [← mul_assoc,scale]
    linarith only [count]
  exact le_of_not_gt fun bad => (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left bad (pow_pos qp _))

/-- Along any choice of forbidden orders k(r)>r eventually, the registered
Turán densities tend to one as the uniformity tends to infinity. -/
theorem tendsto_one (k : ℕ → ℕ) (d : ℕ → ℝ)
    (valid : ∀ᶠ r : ℕ in atTop, r < k r)
    (hd : ∀ r, r < k r → HasDensity (k r) r (d r)) : Tendsto d atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have gap : 0 < 1-a := sub_pos.mpr ha
    obtain ⟨q,hq⟩ := exists_nat_gt (max (1 : ℝ) (1/(1-a)))
    have qone : 1 < (q : ℝ) := (le_max_left _ _).trans_lt hq
    have qp : 0 < (q : ℝ) := by linarith
    have qnat : 0 < q := by exact_mod_cast qp
    have qlarge : 1/(1-a) < (q : ℝ) := (le_max_right _ _).trans_lt hq
    have reach : a < 1-1/(q : ℝ) := by
      have h : 1/(q : ℝ) < 1-a := (div_lt_iff₀ qp).mpr
        (by simpa only [mul_comm] using (div_lt_iff₀ gap).mp qlarge)
      linarith
    let z : ℝ := ((q : ℝ)-1)/(q : ℝ)
    have zn : 0 ≤ z := div_nonneg (sub_nonneg.mpr qone.le) qp.le
    have zlt : z < 1 := (div_lt_one qp).mpr (by linarith)
    have pows : Tendsto (fun r : ℕ => z^r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one zn zlt
    have lim : Tendsto (fun r : ℕ => 1-1/(q : ℝ)-(q : ℝ)*z^r) atTop (𝓝 (1-1/(q : ℝ))) := by
      simpa only [mul_zero,sub_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1-1/(q : ℝ)) atTop _).sub
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (q : ℝ)) atTop _).mul pows)
    filter_upwards [(tendsto_order.mp lim).1 a reach,valid] with r below ok
    exact below.trans_le (density_lower qnat ok (hd r ok))
  · intro b hb
    filter_upwards [valid] with r ok
    exact ((density_le_one_sub_inv_choose ok.le (hd r ok)).trans
      (sub_le_self _ (by positivity))).trans_lt hb

#print axioms density_lower
#print axioms tendsto_one
end FleetHelpers.ResidueCover

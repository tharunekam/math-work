import PricedFlowDebt

/-! Scalar and finite incidence inequalities for the changing-network
conflict support bound. Flow existence and cube identification are separate. -/

open Finset
open scoped BigOperators Classical

namespace MathFleet.W58.CrossNetworkEnvelope

theorem local_envelope {m d j mu e a : ℝ}
    (hflow : a ≤ 1 + mu * (m - d + j))
    (hsat : d ≤ a + e) :
    (1 + mu) * d - 1 - mu * m ≤ e + mu * j := by
  linarith

theorem excess_envelope {m d r mu gamma b : ℝ}
    (hgap : r + 1 ≤ d)
    (hcap : gamma ≤ 1 + mu)
    (hgamma : gamma = (1 + mu) * (r + 1) - 1 - mu * m)
    (hlocal : (1 + mu) * d - 1 - mu * m ≤ b) :
    gamma * (d - r) ≤ b := by
  have hm : 0 ≤ (1 + mu - gamma) * (d - r - 1) :=
    mul_nonneg (sub_nonneg.mpr hcap) (by linarith)
  calc
    gamma * (d - r) ≤ gamma + (1 + mu) * (d - r - 1) := by nlinarith
    _ = (1 + mu) * d - 1 - mu * m := by rw [hgamma]; ring
    _ ≤ b := hlocal

noncomputable def endpointLoad {E Q : Type*} [Fintype E] [DecidableEq Q]
    (tail head : E → Q) (w : E → ℝ) (v : Q) : ℝ :=
  ∑ e, ((if tail e = v then w e else 0) + (if head e = v then w e else 0))

theorem endpoint_load_nonneg {E Q : Type*} [Fintype E] [DecidableEq Q]
    (tail head : E → Q) (w : E → ℝ) (v : Q)
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ endpointLoad tail head w v := by
  unfold endpointLoad
  apply Finset.sum_nonneg
  intro e _
  have h1 : 0 ≤ (if tail e = v then w e else 0) := by
    split_ifs
    · exact hw e
    · exact le_refl 0
  have h2 : 0 ≤ (if head e = v then w e else 0) := by
    split_ifs
    · exact hw e
    · exact le_refl 0
  exact add_nonneg h1 h2

theorem sum_endpoint_load {E Q : Type*} [Fintype E] [Fintype Q] [DecidableEq Q]
    (tail head : E → Q) (w : E → ℝ) :
    (∑ v, endpointLoad tail head w v) = 2 * ∑ e, w e := by
  calc
    (∑ v, endpointLoad tail head w v) =
        ∑ v, ∑ e, ((if tail e = v then w e else 0) +
          (if head e = v then w e else 0)) := rfl
    _ = ∑ e, ∑ v, ((if tail e = v then w e else 0) +
          (if head e = v then w e else 0)) := Finset.sum_comm
    _ = 2 * ∑ e, w e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_add_distrib]
      simp [eq_comm, two_mul]

/-- The gap condition holds for integer degrees and an integer threshold.
The two arc weights are the positive flow-envelope increment and the
indicator of a reference double-absent edge. -/
theorem aggregate_envelope {E Q : Type*} [Fintype E] [Fintype Q] [DecidableEq Q]
    (tail head : E → Q) (w z : E → ℝ) (d : Q → ℝ)
    (m r mu gamma : ℝ)
    (hmu : 0 ≤ mu) (hcap : gamma ≤ 1 + mu)
    (hgamma : gamma = (1 + mu) * (r + 1) - 1 - mu * m)
    (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e)
    (hgap : ∀ v, d v ≤ r ∨ r + 1 ≤ d v)
    (hlocal : ∀ v, (1 + mu) * d v - 1 - mu * m ≤
      endpointLoad tail head w v + mu * endpointLoad tail head z v) :
    gamma * (∑ v, max (d v - r) 0) ≤
      2 * ((∑ e, w e) + mu * ∑ e, z e) := by
  have hp : ∀ v, gamma * max (d v - r) 0 ≤
      endpointLoad tail head w v + mu * endpointLoad tail head z v := by
    intro v
    rcases hgap v with hv | hv
    · rw [max_eq_right (sub_nonpos.mpr hv), mul_zero]
      exact add_nonneg (endpoint_load_nonneg tail head w v hw)
        (mul_nonneg hmu (endpoint_load_nonneg tail head z v hz))
    · rw [max_eq_left (show 0 ≤ d v - r by linarith)]
      exact excess_envelope hv hcap hgamma (hlocal v)
  calc
    gamma * (∑ v, max (d v - r) 0) =
      ∑ v, gamma * max (d v - r) 0 := Finset.mul_sum _ _ _
    _ ≤ ∑ v, (endpointLoad tail head w v + mu * endpointLoad tail head z v) :=
      Finset.sum_le_sum (fun v _ => hp v)
    _ = 2 * ((∑ e, w e) + mu * ∑ e, z e) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [sum_endpoint_load]
      ring

#print axioms local_envelope
#print axioms excess_envelope
#print axioms endpoint_load_nonneg
#print axioms sum_endpoint_load
#print axioms aggregate_envelope

end MathFleet.W58.CrossNetworkEnvelope

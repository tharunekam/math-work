import FleetHelpers.TemplateForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace FleetHelpers.StationaryForms
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Integer coefficient matrix for a signed mixture of stationary slices. -/
def mixture (l : I → ℤ) (A : I → I → I → ℤ) (i j : I) : ℤ :=
  ∑ t, l t * (5 - 9 * A t i j)

def slice (A : I → I → I → ℤ) (x : I → ℝ) (t : I) : ℝ :=
  ∑ i, ∑ j, (A t i j : ℝ) * x i * x j

private theorem exchange (f : I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ t, f t i j) = ∑ t, ∑ i, ∑ j, f t i j := by
  calc
    _ = ∑ i, ∑ t, ∑ j, f t i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem upper (A : I → I → I → ℤ) (l : I → ℤ) (r : J → I → ℤ)
    (x : I → ℝ) (D : ℝ)
    (inside : FleetHelpers.ConeCertificates.generated (fun a i => (r a i : ℝ)) x)
    (mass : ∑ i, x i = 1)
    (stationary : ∀ t, slice A x t = D)
    (positive : 0 < ∑ t, l t)
    (cert : ∀ a b, 0 ≤ ∑ i, ∑ j, mixture l A i j * r a i * r b j) :
    D ≤ 5 / 9 := by
  have verts (a b : J) : 0 ≤ ∑ i, ∑ j, (mixture l A i j : ℝ) * (r a i : ℝ) * (r b j : ℝ) := by
    exact_mod_cast cert a b
  have h := FleetHelpers.TemplateForms.pair_certificate
    (fun i j => (mixture l A i j : ℝ)) (fun a i => (r a i : ℝ)) x inside verts
  have expand (i j : I) : (mixture l A i j : ℝ) * x i * x j =
      ∑ t, (l t : ℝ) * ((5 - 9 * (A t i j : ℝ)) * x i * x j) := by
    unfold mixture
    push_cast
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp_rw [expand] at h
  rw [exchange] at h
  have collapse (t : I) : (∑ i, ∑ j, (l t : ℝ) * ((5 - 9 * (A t i j : ℝ)) * x i * x j)) =
      (l t : ℝ) * (5 - 9 * slice A x t) := by
    have split (i j : I) : (5 - 9 * (A t i j : ℝ)) * x i * x j =
        5 * x i * x j - 9 * ((A t i j : ℝ) * x i * x j) := by ring
    simp_rw [split]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mass, mul_one, slice]
  simp_rw [collapse, stationary] at h
  rw [← Finset.sum_mul] at h
  have pos : 0 < ∑ t, (l t : ℝ) := by exact_mod_cast positive
  have hg : 0 ≤ 5 - 9 * D := nonneg_of_mul_nonneg_right h pos
  linarith
end FleetHelpers.StationaryForms

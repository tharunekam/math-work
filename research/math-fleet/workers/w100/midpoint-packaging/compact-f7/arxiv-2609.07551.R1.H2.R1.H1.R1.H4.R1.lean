import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H1_R1
import Mathlib

noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity.LiftedSection
class AxialStationarity : Prop where
  stationary : ∀ (n : ℕ) (R : LiftedSection n), (∀ q ∈ R.domain, R.Maximizes q) →
    (∀ q ∈ R.domain, Nonempty (OrientedEndpointChart R.field q)) →
    ∀ p ∈ R.domain, fderiv ℝ R.field p (R.axis p) = 0

end EuclideanMidpointRigidity.LiftedSection

open EuclideanMidpointRigidity (Space LiftedSection HorizontalPatch ScalarJetAmplitude fixedDirections)
namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1

/-- The entire field is stationary along each maximizing lifted ruling. -/
def H1 : Prop := ScalarJetAmplitude → LiftedSection.AxialStationarity

/-- Once motion along the rulings is stationary, its derivatives through order two
are also inactive for the spatial tensor derivative on a horizontal patch. -/
def H2 : Prop :=
  ScalarJetAmplitude → LiftedSection.AxialStationarity → ∀ (d : ℕ) (S : LiftedSection d),
    HorizontalPatch S → HorizontalPatch.InactiveThrough S 2

/-- Second-order inactivity yields a single stationary direction on a subball,
chosen as the value of the idempotent at its center. -/
def H3 : Prop :=
  ScalarJetAmplitude → ∀ (d : ℕ) (S : LiftedSection d), HorizontalPatch S → S.domain.Nonempty →
    HorizontalPatch.InactiveThrough S 2 → ∃ p ∈ S.domain, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ S.domain ∧
      ∀ x ∈ ball p r, fderiv ℝ S.field x (S.idempotent p) = 0

/-- A center idempotent that is stationary throughout a ball yields a nonzero
direction fixed both as a derivative direction and as a tensor input. -/
def H4 : Prop :=
  ScalarJetAmplitude → ∀ (d : ℕ) (S : LiftedSection d), HorizontalPatch S → S.domain.Nonempty →
    (∃ p ∈ S.domain, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ S.domain ∧
      ∀ x ∈ ball p r, fderiv ℝ S.field x (S.idempotent p) = 0) →
    ∃ p ∈ S.domain, ∃ s : ℝ, 0 < s ∧ ball p s ⊆ S.domain ∧ ∃ z ∈ fixedDirections S.field (ball p s), z ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.H4 := by
  intro rulings second axis fixed scalar d S patch ne
  have initial := second scalar (rulings scalar) d S patch
  exact fixed scalar d S patch ne (axis scalar d S patch ne initial)

end OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1
end

import OmaCubicField
import OmaMidpointBridge
import EuclideanMidpointRigidity.Rigidity
import Mathlib

namespace OMA.S_arxiv_2609_07551
open EuclideanMidpointRigidity
open scoped ContDiff

theorem main : ∀ (d : ℕ) (Ω : Set (Space d)) (K : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ K Ω →
    (∀ x ∈ Ω, CubicSymmetric (K x)) → MidpointInvariant Ω K →
    ∀ x ∈ Ω, ∀ y ∈ Ω, K x = K y := by
  intro d Ω K hΩ hconn hK hs hm
  obtain ⟨C,hC,hval⟩ := exists_cubic_field hK hs
  obtain ⟨c,hc⟩ := EuclideanMidpointRigidity.euclidean_midpoint_rigidity
    Ω C hΩ hconn.isPreconnected hC (canonical_invariance_of_oma hΩ hC hval hm)
  intro x hx y hy
  rw [← hval x hx, ← hval y hy, hc x hx, hc y hy]

end OMA.S_arxiv_2609_07551

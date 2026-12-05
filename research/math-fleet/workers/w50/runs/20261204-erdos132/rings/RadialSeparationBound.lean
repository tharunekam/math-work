import SeparatedCircles
import DiskClusters

namespace Erdos132.SeparatedCircles

open Erdos132.CircleIncidence Finset Metric
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Uniform linear growth of the number of rare distances on concentric circles
whose occupied radii are separated by a fixed fraction of the enclosing radius.
The center is allowed as a site. The constant depends only on that fraction. -/
theorem cardinal_bound (ε : ℝ) (pos : 0 < ε) :
    ∃ M : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ) (H : Finset ℝ),
      0 < r → (∀ x ∈ A, dist x o ≤ r) → (∀ x ∈ A, dist x o ∈ H) →
      (∀ s ∈ H, ∀ t ∈ H, s ≠ t → ε*r ≤ |s-t|) →
      A.card ≤ M*(2*(rareDistances A).card+1) := by
  obtain ⟨M,cover⟩ := Erdos132.DiskClusters.cover_bound ε pos
  refine ⟨M,?_⟩
  intro A o r H positive bounded levels apart
  exact cover A o r _ positive bounded (fun S inside small =>
    cluster A S o H (ε*r) levels apart inside small)

theorem divergence (ε : ℝ) (pos : 0 < ε) (k : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ) (H : Finset ℝ),
      N ≤ A.card → 0 < r → (∀ x ∈ A, dist x o ≤ r) → (∀ x ∈ A, dist x o ∈ H) →
      (∀ s ∈ H, ∀ t ∈ H, s ≠ t → ε*r ≤ |s-t|) → k ≤ (rareDistances A).card := by
  obtain ⟨M,bound⟩ := cardinal_bound ε pos
  refine ⟨M*(2*k+1)+1,?_⟩
  intro A o r H large positive bounded levels apart
  by_contra! few
  have h := bound A o r H positive bounded levels apart
  have cap := Nat.mul_le_mul_left M (show 2*(rareDistances A).card+1 ≤ 2*k+1 by omega)
  omega

end Erdos132.SeparatedCircles

#print axioms Erdos132.SeparatedCircles.cardinal_bound
#print axioms Erdos132.SeparatedCircles.divergence

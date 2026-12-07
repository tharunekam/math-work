import OptionalCircleCenter
import CircleIncidence

/-! Physical wrapper for the upstream proof credited to @DPS0340.
The Git commit carrying the proof was made by its publisher. -/
namespace Erdos132.PublishedCircleCenter
open CircleIncidence (Plane)
open OMA.S_erdos_132 (rareDistances)

theorem two_rare (A : Finset Plane) (o : Plane) (r : ℝ) (many : 5≤A.card)
    (cover : ∀y∈A,y=o ∨ dist y o=r) : 2≤(rareDistances A).card := by
  apply OptionalCircleCenter.two_rare many
  intro y hy
  rcases cover y hy with eq | radius
  · exact Or.inl eq
  · exact Or.inr ((dist_comm o y).trans radius)

end Erdos132.PublishedCircleCenter
#print axioms Erdos132.PublishedCircleCenter.two_rare

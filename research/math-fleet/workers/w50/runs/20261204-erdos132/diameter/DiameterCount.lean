module
public import DiameterCountBase
public import EndpointChart
public section

namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/-- Hopf–Pannwitz bound on the number of ordered pairs at the diameter. -/
theorem diameter_edges (A : Finset Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = D)).card ≤ 2*A.card := by
  apply diameter_edges_of_charts A D upper
  intro x _ z hz partner
  exact support_chart_of_diameter A x z D pos partner (fun y hy => upper y hy z hz)

#print axioms diameter_edges
end Erdos132.DiameterArc

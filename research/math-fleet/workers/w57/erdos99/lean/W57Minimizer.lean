import W57Centers
import OMAReductions.R_Erdos99_erdos_99_R2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Set Metric EuclideanGeometry

namespace W57.Minimizer

/-- The unit-contact graph has exactly the points of the given configuration
as vertices, including any isolated vertices. -/
def contactGraph (A : Finset ℝ²) : SimpleGraph ↥A where
  Adj p q := dist p.val q.val = 1
  symm := ⟨fun p q hpq => by
    change dist q.val p.val = 1
    rw [dist_comm]
    exact hpq⟩
  loopless := ⟨fun p => by simp⟩

/-- For an actual diameter minimizer, the strict half-diameter covering is
impossible for every assignment of centers constant on the contacts. -/
theorem no_small_centers_of_minimizer {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (c : ℝ² → ℝ²)
    (hcontact : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → c p = c q)
    (hsmall : ∀ p ∈ A, dist p (c p) < diam (A : Set ℝ²) / 2) : False :=
  W57.Centers.no_small_contact_centers
    (OMA.R_Erdos99_erdos_99_R2.no_contracting_velocity hA hmin) c hcontact hsmall

/-- One contact component of a diameter minimizer cannot fit into *any*
open ball of radius half the diameter of the full configuration. -/
theorem exists_large_contact_component {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    ∃ C : (contactGraph A).ConnectedComponent, ∀ o : ℝ²,
      ∃ p : ↥A, p ∈ C.supp ∧ diam (A : Set ℝ²) / 2 ≤ dist p.val o := by
  classical
  by_contra! hall
  choose center hcenter using hall
  let c (p : ℝ²) : ℝ² :=
    if hp : p ∈ A then center ((contactGraph A).connectedComponentMk ⟨p, hp⟩) else 0
  apply no_small_centers_of_minimizer hA hmin c
  · intro p hp q hq he
    have hadj : (contactGraph A).Adj ⟨p, hp⟩ ⟨q, hq⟩ := he
    have hsame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    simpa only [c, dif_pos hp, dif_pos hq] using congrArg center hsame
  · intro p hp
    let x : ↥A := ⟨p, hp⟩
    have hx : x ∈ ((contactGraph A).connectedComponentMk x).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    simpa only [c, dif_pos hp] using hcenter ((contactGraph A).connectedComponentMk x) x hx

end W57.Minimizer

#print axioms W57.Minimizer.no_small_centers_of_minimizer
#print axioms W57.Minimizer.exists_large_contact_component

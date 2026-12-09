import W57Minimizer

open Set Metric EuclideanGeometry
open scoped InnerProductSpace

namespace W57.Directions

/-- Within a single contact component, the outward directions of its
incident diameter pairs cannot all lie in an open half-plane. Only
endpoints of diameter pairs enter this conclusion. -/
theorem exists_component_spanning_diameter_directions {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    ∃ C : (W57.Minimizer.contactGraph A).ConnectedComponent,
      ∀ e : ℝ², ∃ p : ↥A, p ∈ C.supp ∧ ∃ q ∈ A,
        dist p.val q = diam (A : Set ℝ²) ∧ ⟪p.val - q, e⟫_ℝ ≤ 0 := by
  classical
  let G := W57.Minimizer.contactGraph A
  by_contra! hall
  choose dir hdir using hall
  let u (p : ℝ²) := if hp : p ∈ A then dir (G.connectedComponentMk ⟨p, hp⟩) else 0
  have hpos (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A)
      (hd : dist p q = diam (A : Set ℝ²)) : 0 < ⟪p - q, u p⟫_ℝ := by
    let x : ↥A := ⟨p, hp⟩
    have hx : x ∈ (G.connectedComponentMk x).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    simpa only [u, dif_pos hp] using hdir (G.connectedComponentMk x) x hx q hq hd
  have hcontact (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hd : dist p q = 1) :
      u p = u q := by
    have hadj : G.Adj ⟨p, hp⟩ ⟨q, hq⟩ := hd
    have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    simpa only [u, dif_pos hp, dif_pos hq] using congrArg dir heq
  obtain ⟨p, hp, q, hq, hd, hvel⟩ :=
    OMA.R_Erdos99_erdos_99_R2.no_contracting_velocity hA hmin (fun p => -u p) (by
      intro p hp q hq hd
      simp [hcontact p hp q hq hd])
  have h₁ := hpos p hp q hq hd
  have h₂ := hpos q hq p hp (by rwa [dist_comm])
  rw [show q - p = -(p - q) by abel, inner_neg_left] at h₂
  rw [inner_sub_right, inner_neg_right, inner_neg_right] at hvel
  linarith

end W57.Directions

#print axioms W57.Directions.exists_component_spanning_diameter_directions

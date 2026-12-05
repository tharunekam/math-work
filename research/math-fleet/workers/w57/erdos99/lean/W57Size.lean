import W57GraphBall
import W57Minimizer

open Set Metric EuclideanGeometry

namespace W57.Minimizer

/-- A diameter minimizer has a connected component of its unit-contact
graph containing at least one more vertex than the diameter. The same
component cannot fit in any open ball of half that diameter. -/
theorem exists_contact_component_size {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    ∃ C : (contactGraph A).ConnectedComponent,
      diam (A : Set ℝ²) + 1 ≤ (Nat.card C : ℝ) ∧
      ∀ o : ℝ², ∃ p : ↥A, p ∈ C.supp ∧ diam (A : Set ℝ²) / 2 ≤ dist p.val o := by
  classical
  obtain ⟨C, hC⟩ := exists_large_contact_component hA hmin
  letI : Fintype C := Fintype.ofFinite C
  let f : C → ℝ² := fun v => v.val.val
  have hedge : ∀ ⦃v w : C⦄, C.toSimpleGraph.Adj v w → dist (f v) (f w) ≤ 1 := by
    intro v w hvw
    exact (show dist (f v) (f w) = 1 from hvw).le
  obtain ⟨o, hclose⟩ := W57.GraphBall.connected_enclosing_ball
    C.toSimpleGraph C.connected_toSimpleGraph f hedge
  obtain ⟨p, hp, hfar⟩ := hC o
  have hnear := hclose (⟨p, hp⟩ : C)
  change dist p.val o ≤ ((Fintype.card C : ℝ) - 1) / 2 at hnear
  refine ⟨C, ?_, hC⟩
  rw [Nat.card_eq_fintype_card]
  linarith

/-- In terms of total cardinality, some contact component contains at
least half the square root of π times the number of points. -/
theorem exists_component_sqrt_card {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    ∃ C : (contactGraph A).ConnectedComponent,
      Real.sqrt (Real.pi * (A.card : ℝ)) / 2 ≤ (Nat.card C : ℝ) := by
  obtain ⟨C, hsize, _⟩ := exists_contact_component_size hA hmin
  obtain ⟨p, hp, _, _, _⟩ := hA.2
  have hpack := OMA.R_Erdos99_erdos_99_R2.disk_packing_lower_bound A ⟨p, hp⟩ hA.1
  have hnon : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have hbound : Real.sqrt (Real.pi * (A.card : ℝ)) ≤ 2 * (diam (A : Set ℝ²) + 1) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by linarith)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hpack]
  exact ⟨C, by linarith⟩

end W57.Minimizer

#print axioms W57.Minimizer.exists_contact_component_size
#print axioms W57.Minimizer.exists_component_sqrt_card

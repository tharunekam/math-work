import DiameterCount
import EndpointEdges
import CollinearRare

namespace Erdos132.DiameterArc
open Finset OMA.S_erdos_132
open scoped Classical

/-- A diameter-spanning configuration has multiplicity at most its cardinality
at every realized length. -/
theorem endpoint_edges (A : Finset Plane) (d D : ℝ) (pos : 0 < D)
    (leD : d ≤ D) (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2*A.card := by
  rcases leD.lt_or_eq with small | eq
  · apply subdiameter_edges_of_charts A d D small upper diam
    intro x hx
    obtain ⟨z,hz,partner⟩ := diam x hx
    exact support_chart_of_diameter A x z D pos partner (fun y hy => upper y hy z hz)
  · rw [eq]
    exact diameter_edges A D pos upper

theorem all_rare_of_diameter_spanning (A : Finset Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro d hd
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp hd
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
  have hle : d ≤ D := eq ▸ upper x hx y hy
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (endpoint_edges A d D pos hle upper diam)⟩

/-- At least ceil((n−1)/2) distinct rare lengths occur if every site
attains the common diameter. -/
theorem twice_rare_ge_pred (A : Finset Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D) :
    A.card-1 ≤ 2*(rareDistances A).card := by
  classical
  rw [all_rare_of_diameter_spanning A D pos upper diam]
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  change A.card-1 ≤ 2*J.card
  by_cases h0 : A.card = 0
  · simp [h0]
  have count : A.offDiag.card ≤ (2*A.card)*J.card := calc
    A.offDiag.card = ∑ d ∈ J, (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
      card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
    _ ≤ ∑ _ ∈ J, 2*A.card := by
      apply sum_le_sum
      intro d hd
      obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp hd
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
      apply endpoint_edges A d D pos _ upper diam
      exact eq ▸ upper x hx y hy
    _ = (2*A.card)*J.card := by simp [Nat.mul_comm]
  have side : A.offDiag.card = A.card*(A.card-1) := by rw [offDiag_card,Nat.mul_sub]; simp
  rw [side] at count
  have mul : A.card*(A.card-1) ≤ A.card*(2*J.card) := by
    calc
      _ ≤ (2*A.card)*J.card := count
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left mul (by omega)

/-- Every planar configuration of at least two sites has a realized rare
distance, namely its largest pairwise distance. -/
theorem one_le_rare_of_two_le_card (A : Finset Plane) (hn : 2 ≤ A.card) :
    1 ≤ (rareDistances A).card := by
  classical
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (by omega : 1 < A.card)
  have hJ : J.Nonempty :=
    ⟨dist u v,mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,hne⟩,rfl⟩⟩
  let D := J.max' hJ
  have hd : D ∈ J := max'_mem J hJ
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp hd
  have pos : 0 < D := eq ▸ dist_pos.mpr (mem_offDiag.mp hab).2.2
  have upper (y : Plane) (hy : y ∈ A) (z : Plane) (hz : z ∈ A) : dist y z ≤ D := by
    by_cases h : y = z
    · simpa [h] using pos.le
    · exact le_max' J _ (mem_image.mpr ⟨(y,z),mem_offDiag.mpr ⟨hy,hz,h⟩,rfl⟩)
  have rare : D ∈ rareDistances A := mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (diameter_edges A D pos upper)⟩
  exact card_pos.mpr ⟨D,rare⟩

#print axioms one_le_rare_of_two_le_card
#print axioms all_rare_of_diameter_spanning
#print axioms twice_rare_ge_pred
end Erdos132.DiameterArc

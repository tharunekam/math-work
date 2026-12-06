import RotatingFamilyMatching

namespace Erdos132.RotationFrequencies

open Finset
open scoped Classical

abbrev Label := ℕ × ℂ

noncomputable def point (u : ℂ) (x : Label) : ℂ := u^(2^x.1)*x.2

noncomputable def rows (L : Finset Label) : Finset Row :=
  ((L ×ˢ L).filter (fun p => p.1.1≠p.2.1)).image
    (fun p => edgeRow p.1.1 p.2.1 p.1.2 p.2.2)

noncomputable def stationary (L : Finset Label) : Finset ℝ :=
  insert 0 (((L ×ˢ L).filter (fun p => p.1.1=p.2.1)).image
    (fun p => ‖p.1.2-p.2.2‖^2))

theorem edge_mem {L : Finset Label} {x y : Label} (hx : x∈L) (hy : y∈L) (ne : x.1≠y.1) :
    edgeRow x.1 y.1 x.2 y.2∈rows L :=
  mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩,rfl⟩

private theorem valid_rows (L : Finset Label) (nonzero : ∀ x∈L,x.2≠0) :
    ∀ h∈rows L,0<h.1 ∧ h.2.2≠0 := by
  intro h hh
  obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp hh
  obtain ⟨pair,ne⟩ := mem_filter.mp edge
  change x.1 ≠ y.1 at ne
  obtain ⟨hx,hy⟩ := mem_product.mp pair
  by_cases fwd : x.1<y.1
  · rw [edgeRow,if_pos fwd]
    exact ⟨gap_pos fwd,mul_ne_zero (nonzero _ hy) (by simpa using nonzero _ hx)⟩
  · rw [edgeRow,if_neg fwd]
    exact ⟨gap_pos (show y.1 < x.1 by omega),mul_ne_zero (nonzero _ hx) (by simpa using nonzero _ hy)⟩

theorem stationary_edge {L : Finset Label} {x y : Label} (hx : x∈L) (hy : y∈L) (eq : x.1=y.1)
    {u : ℂ} (unit : ‖u‖=1) : ‖point u x-point u y‖^2∈stationary L := by
  have same : ‖point u x-point u y‖^2=‖x.2-y.2‖^2 := by
    unfold point
    rw [eq,← mul_sub,norm_mul,norm_pow,unit,one_pow,one_mul]
  rw [same]
  exact mem_insert_of_mem (mem_image.mpr
    ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,eq⟩,rfl⟩)

structure GoodFamily (L : Finset Label) (u : ℂ) : Prop where
  injective : Set.InjOn (rowValue u) (↑(rows L) : Set Row)
  apart : Disjoint ((rows L).image (rowValue u)) (stationary L)

theorem good_family (L : Finset Label) (nonzero : ∀ x∈L,x.2≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → GoodFamily L u := by
  obtain ⟨E,inj⟩ := exact_image_card (rows L) (valid_rows L nonzero)
  obtain ⟨F,apart⟩ := avoid_static (rows L) (stationary L) (valid_rows L nonzero)
  refine ⟨E∪F,?_⟩
  intro u unit out
  exact ⟨injOn_of_card_image_eq (inj u unit (fun h => out (mem_union_left _ h))),
    apart u unit (fun h => out (mem_union_right _ h))⟩

/-- In the entire placed configuration a moving edge length determines at
most one opposite labelled site from a fixed site. -/
theorem unique_neighbor {L : Finset Label} (nonzero : ∀ x∈L,x.2≠0)
    {u : ℂ} (unit : ‖u‖=1) (good : GoodFamily L u) {d : ℝ}
    (moving : d^2∈(rows L).image (rowValue u))
    {x y z : Label} (hx : x∈L) (hy : y∈L) (hz : z∈L)
    (hxy : ‖point u x-point u y‖=d) (hxz : ‖point u x-point u z‖=d) : y=z := by
  have noStatic := disjoint_left.mp good.apart moving
  have sep {w : Label} (hw : w∈L) (hit : ‖point u x-point u w‖=d) : x.1≠w.1 := by
    intro same
    have inside := stationary_edge hx hw same unit
    rw [hit] at inside
    exact noStatic inside
  have xy := sep hy hxy
  have xz := sep hz hxz
  have vy : rowValue u (edgeRow x.1 y.1 x.2 y.2)=d^2 :=
    (edge_sq xy x.2 y.2 unit).symm.trans (congrArg (fun t : ℝ => t^2) hxy)
  have vz : rowValue u (edgeRow x.1 z.1 x.2 z.2)=d^2 :=
    (edge_sq xz x.2 z.2 unit).symm.trans (congrArg (fun t : ℝ => t^2) hxz)
  have equal := good.injective (edge_mem hx hy xy) (edge_mem hx hz xz) (vy.trans vz.symm)
  obtain ⟨sameBody,sameSite⟩ := edge_row_left xy xz (nonzero _ hx) equal
  exact Prod.ext sameBody sameSite

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.good_family
#print axioms Erdos132.RotationFrequencies.unique_neighbor

import RobustPencilIncidence

namespace Erdos132.RobustPencilIncidence
open Finset
open scoped Classical

/-- Ordered edges at a single length, with diagonal pairs removed. -/
noncomputable def edges (A : Finset Plane) (d : ℝ) : Finset (Plane×Plane) :=
  A.offDiag.filter (fun p=>dist p.1 p.2=d)

/-- In this orientation the second site is a designated exceptional centre. -/
private noncomputable def ports (A W : Finset Plane) (P : Finset ℝ) : Finset (Plane×Plane) :=
  A.biUnion (fun z=>({z}:Finset Plane) ×ˢ W.filter (fun w=>dist z w∈P))

private theorem mem_ports (A W : Finset Plane) (P : Finset ℝ) {z w : Plane}
    (hz : z∈A) (hw : w∈W) (hit : dist z w∈P) : (z,w)∈ports A W P := by
  classical
  exact mem_biUnion.mpr ⟨z,hz,mem_product.mpr ⟨mem_singleton_self z,mem_filter.mpr ⟨hw,hit⟩⟩⟩

private theorem ports_card (A W : Finset Plane) (d e : ℝ) :
    (ports A W {d,e}).card≤∑z∈A,(W.filter (fun w=>dist z w∈({d,e}:Finset ℝ))).card := by
  classical
  have hb : (ports A W {d,e}).card ≤
      ∑z∈A,(({z}:Finset Plane) ×ˢ W.filter (fun w=>dist z w∈({d,e}:Finset ℝ))).card :=
    Finset.card_biUnion_le
  simpa only [Finset.card_product,Finset.card_singleton,one_mul] using hb

/-- Combined two-length edge count, for an arbitrary exceptional centre set.
The only support hypothesis concerns edges with both endpoints outside W. -/
theorem edge_cover_of_centre_cost (A B W : Finset Plane) {d e : ℝ} (ne : d≠e)
    (cost : ℕ) (bound : (∑z∈A,(W.filter (fun w=>dist z w∈({d,e}:Finset ℝ))).card)≤cost)
    (supported : ∀x∈A, ∀y∈A, x≠y→x∉W→y∉W→
      (dist x y=d ∨ dist x y=e)→x∈B ∧ y∈B) :
    (edges A d).card+(edges A e).card ≤
      (edges B d).card+(edges B e).card+2*cost := by
  classical
  let Z := ports A W {d,e}
  let V := (edges B d∪edges B e) ∪ (Z∪Z.image Prod.swap)
  have cover : edges A d∪edges A e ⊆ V := by
    rintro ⟨x,y⟩ h
    have data : (x∈A ∧ y∈A ∧ x≠y) ∧ (dist x y=d ∨ dist x y=e) := by
      rcases mem_union.mp h with h|h
      · exact ⟨mem_offDiag.mp (mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
      · exact ⟨mem_offDiag.mp (mem_filter.mp h).1,Or.inr (mem_filter.mp h).2⟩
    obtain ⟨⟨hx,hy,diff⟩,ht⟩ := data
    have hit : dist x y ∈ ({d,e}:Finset ℝ) := by simpa only [mem_insert,mem_singleton] using ht
    by_cases wx : x∈W
    · have rev : (y,x)∈Z := mem_ports A W _ hy wx (by simpa [dist_comm] using hit)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y,x),rev,rfl⟩))
    by_cases wy : y∈W
    · exact mem_union_right _ (mem_union_left _ (mem_ports A W _ hx wy hit))
    obtain ⟨bx,by'⟩ := supported x hx y hy diff wx wy ht
    have core : (x,y)∈B.offDiag := mem_offDiag.mpr ⟨bx,by',diff⟩
    rcases ht with eq|eq
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨core,eq⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨core,eq⟩))
  have disj : Disjoint (edges A d) (edges A e) := by
    apply Finset.disjoint_left.mpr
    intro z hd he
    exact ne ((mem_filter.mp hd).2.symm.trans (mem_filter.mp he).2)
  have z : Z.card ≤ cost := (ports_card A W d e).trans bound
  have total := (card_le_card cover).trans
    (Finset.card_union_le (edges B d∪edges B e) (Z∪Z.image Prod.swap))
  have b := Finset.card_union_le (edges B d) (edges B e)
  have p := Finset.card_union_le Z (Z.image Prod.swap)
  have q : (Z.image Prod.swap).card≤Z.card := Finset.card_image_le
  rw [Finset.card_union_of_disjoint disj] at total
  omega

/-- Eliminates the ordered counts once the two distances are globally frequent
and each has a rank-based cap on the support. -/
theorem two_frequent_budget (A B W : Finset Plane) {d e : ℝ} (ne : d≠e)
    (hd : A.card < (edges A d).card/2) (he : A.card < (edges A e).card/2)
    (cap : ℕ) (bd : (edges B d).card≤2*cap) (be : (edges B e).card≤2*cap)
    (supported : ∀x∈A, ∀y∈A, x≠y→x∉W→y∉W→
      (dist x y=d ∨ dist x y=e)→x∈B ∧ y∈B) :
    A.card+2≤4*(W.card*(W.card-1))+2*cap := by
  have h := edge_cover_of_centre_cost A B W ne _ (two_radii A W d e) supported
  omega

/-- The deterministic incidence excess can be inserted directly; the conversion
from ordered ports to globally frequent unordered multiplicities is exact. -/
theorem two_frequent_of_centre_excess (A B W : Finset Plane) {d e : ℝ} (ne : d≠e)
    (hd : A.card < (edges A d).card/2) (he : A.card < (edges A e).card/2)
    (excess cap : ℕ)
    (bound : (∑z∈A,(W.filter (fun w=>dist z w∈({d,e}:Finset ℝ))).card)≤A.card+excess)
    (bd : (edges B d).card≤2*cap) (be : (edges B e).card≤2*cap)
    (supported : ∀x∈A, ∀y∈A, x≠y→x∉W→y∉W→
      (dist x y=d ∨ dist x y=e)→x∈B ∧ y∈B) :
    A.card+2≤excess+2*cap := by
  have h := edge_cover_of_centre_cost A B W ne _ bound supported
  omega

/-- Every incidence from H into W lies in a row of H∪W. This is the
localization that removes the n/J term in the heavy-site argument. -/
theorem local_rank_rows (H W : Finset Plane) (P : Finset ℝ)
    (positive : ∀d∈P,0<d) :
    (∑x∈H,(W.filter (fun w=>dist x w∈P)).card) ≤
      ∑d∈P,(edges (H∪W) d).card := by
  classical
  let row (x : Plane) := ({x}:Finset Plane) ×ˢ W.filter (fun w=>dist x w∈P)
  have disj : (↑H : Set Plane).PairwiseDisjoint row := by
    intro x _ y _ xy
    apply Finset.disjoint_left.mpr
    intro e hx hy
    have ex : e.1=x := mem_singleton.mp (mem_product.mp hx).1
    have ey : e.1=y := mem_singleton.mp (mem_product.mp hy).1
    exact xy (ex.symm.trans ey)
  have eq : (H.biUnion row).card=∑x∈H,(W.filter (fun w=>dist x w∈P)).card := by
    rw [Finset.card_biUnion disj]
    simp [row]
  have cover : H.biUnion row ⊆ P.biUnion (edges (H∪W)) := by
    rintro ⟨x,w⟩ h
    obtain ⟨z,hz,edge⟩ := mem_biUnion.mp h
    obtain ⟨ex,ew⟩ := mem_product.mp edge
    have same : x=z := mem_singleton.mp ex
    subst z
    obtain ⟨hw,member⟩ := mem_filter.mp ew
    have diff : x≠w := dist_pos.mp (positive _ member)
    exact mem_biUnion.mpr ⟨_,member,mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨mem_union_left _ hz,mem_union_right _ hw,diff⟩,rfl⟩⟩
  rw [←eq]
  exact (card_le_card cover).trans card_biUnion_le

end Erdos132.RobustPencilIncidence
#print axioms Erdos132.RobustPencilIncidence.edge_cover_of_centre_cost
#print axioms Erdos132.RobustPencilIncidence.two_frequent_of_centre_excess
#print axioms Erdos132.RobustPencilIncidence.two_frequent_budget
#print axioms Erdos132.RobustPencilIncidence.local_rank_rows

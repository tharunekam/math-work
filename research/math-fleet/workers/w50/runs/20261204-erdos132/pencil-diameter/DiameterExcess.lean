import HereditaryEdgeBudget
import OMAReductions.R_erdos_132_R2

namespace Erdos132.HereditaryEdgeBudget
open Finset
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def lengths (A : Finset Plane) := A.offDiag.image (fun p=>dist p.1 p.2)

private theorem length_mem {A : Finset Plane} {x y : Plane} (hx : x∈A) (hy : y∈A) (ne : x≠y) :
    dist x y∈lengths A := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩

/-- With the true diameter the sharp projected-degree excess coefficient is
one. Every restricted diameter graph has at most one unordered edge per site. -/
theorem diameter_excess (A W : Finset Plane) (sub : W⊆A) {d : ℝ}
    (positive : 0<d) (largest : ∀r∈lengths A,r≤d) :
    (∑x∈A,((W.filter (fun w=>dist x w=d)).card-1))≤W.card := by
  classical
  have h := Erdos132.HereditaryEdgeBudget.excess A W sub (fun x w=>dist x w=d)
    (fun x w eq=>(dist_comm w x).trans eq) 1 (by
      intro U uA
      have full : cut U U (fun x w=>dist x w=d)=
          U.offDiag.filter (fun p=>dist p.1 p.2=d) := by
        ext p
        constructor
        · intro hp
          obtain ⟨members,eq⟩ := mem_filter.mp hp
          obtain ⟨x,y⟩ := mem_product.mp members
          have ne : p.1≠p.2 := dist_pos.mp (by rwa [eq])
          exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨x,y,ne⟩,eq⟩
        · intro hp
          obtain ⟨members,eq⟩ := mem_filter.mp hp
          obtain ⟨x,y,_⟩ := mem_offDiag.mp members
          exact mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,eq⟩
      rw [full]
      apply OMA.R_erdos_132_R2.offDiag_dist_card_le_of_upper_rank U.card U d 0 rfl positive
      have no : (lengths U).filter (d<·)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨present,g⟩ := mem_filter.mp hr
        obtain ⟨p,hp,rfl⟩ := mem_image.mp present
        obtain ⟨x,y,ne⟩ := mem_offDiag.mp hp
        exact (not_lt_of_ge (largest _ (length_mem (uA x) (uA y) ne))) g
      change ((lengths U).filter (d<·)).card≤0
      rw [no]
      decide)
  simpa only [Nat.one_mul] using h

end Erdos132.HereditaryEdgeBudget
#print axioms Erdos132.HereditaryEdgeBudget.diameter_excess

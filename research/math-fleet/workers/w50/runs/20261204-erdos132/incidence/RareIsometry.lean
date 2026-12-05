import OMAStatements.S_erdos_132

namespace Erdos132.RareIsometry

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def pairs (f : Plane ≃ᵢ Plane) : (Plane × Plane) ↪ (Plane × Plane) where
  toFun p := (f p.1, f p.2)
  inj' := by
    intro x y h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

private theorem off_map (A : Finset Plane) (f : Plane ≃ᵢ Plane) :
    (A.map f.toEquiv.toEmbedding).offDiag = A.offDiag.map (pairs f) := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,fun eq => ne (congrArg f eq)⟩,rfl⟩
  · intro h
    obtain ⟨⟨p,q⟩,hp,h⟩ := mem_map.mp h
    obtain ⟨pa,qa,ne⟩ := mem_offDiag.mp hp
    change (f p,f q) = (x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact mem_offDiag.mpr ⟨mem_map.mpr ⟨p,pa,rfl⟩,mem_map.mpr ⟨q,qa,rfl⟩,f.injective.ne ne⟩

theorem pairMultiplicity_map (A : Finset Plane) (f : Plane ≃ᵢ Plane) (d : ℝ) :
    pairMultiplicity (A.map f.toEquiv.toEmbedding) d = pairMultiplicity A d := by
  classical
  unfold pairMultiplicity
  rw [off_map, filter_map, card_map]
  have filters : A.offDiag.filter ((fun p : Plane × Plane => dist p.1 p.2 = d) ∘ pairs f) =
      A.offDiag.filter (fun p => dist p.1 p.2 = d) := by
    apply filter_congr
    intro p _
    change (dist (f p.1) (f p.2) = d) ↔ dist p.1 p.2 = d
    rw [f.dist_eq]
  rw [filters]

theorem rareDistances_map (A : Finset Plane) (f : Plane ≃ᵢ Plane) :
    rareDistances (A.map f.toEquiv.toEmbedding) = rareDistances A := by
  classical
  have values : (A.map f.toEquiv.toEmbedding).offDiag.image (fun p => dist p.1 p.2) =
      A.offDiag.image (fun p => dist p.1 p.2) := by
    rw [off_map, map_eq_image, image_image]
    apply image_congr
    intro p _
    exact f.dist_eq p.1 p.2
  ext d
  simp only [rareDistances, values, mem_filter, pairMultiplicity_map, card_map]

end Erdos132.RareIsometry

#print axioms Erdos132.RareIsometry.pairMultiplicity_map
#print axioms Erdos132.RareIsometry.rareDistances_map

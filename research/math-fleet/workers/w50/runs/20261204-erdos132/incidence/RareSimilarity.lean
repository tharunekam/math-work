import OMAStatements.S_erdos_132

namespace Erdos132.RareSimilarity

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pairs (f : Plane ↪ Plane) : (Plane × Plane) ↪ (Plane × Plane) where
  toFun p := (f p.1, f p.2)
  inj' := by
    intro x y h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

private theorem off_map (A : Finset Plane) (f : Plane ↪ Plane) :
    (A.map f).offDiag = A.offDiag.map (pairs f) := by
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


/-- Finite multiplicities transform by the positive scale factor of a similarity.
Only distances between sites of the specified finite configuration are required. -/
theorem multiplicity (A : Finset Plane) (f : Plane ↪ Plane) (k : ℝ) (hk : 0 < k)
    (scale : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = k * dist x y) (d : ℝ) :
    pairMultiplicity (A.map f) (k*d) = pairMultiplicity A d := by
  classical
  unfold pairMultiplicity
  rw [off_map, filter_map, card_map]
  have same : A.offDiag.filter ((fun p : Plane × Plane => dist p.1 p.2 = k*d) ∘ pairs f) =
      A.offDiag.filter (fun p => dist p.1 p.2 = d) := by
    apply filter_congr
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    change (dist (f p.1) (f p.2) = k*d) ↔ dist p.1 p.2 = d
    rw [scale p.1 hx p.2 hy]
    exact ⟨fun h => mul_left_cancel₀ hk.ne' h, congrArg (fun t : ℝ => k*t)⟩
  rw [same]

/-- The realized rare lengths of any finite similarity image are exactly the scaled old ones. -/
theorem rare_map (A : Finset Plane) (f : Plane ↪ Plane) (k : ℝ) (hk : 0 < k)
    (scale : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = k * dist x y) :
    rareDistances (A.map f) = (rareDistances A).image (fun d => k*d) := by
  classical
  have spectrum : (A.map f).offDiag.image (fun p => dist p.1 p.2) =
      (A.offDiag.image (fun p => dist p.1 p.2)).image (fun d => k*d) := by
    rw [off_map,map_eq_image,image_image,image_image]
    apply image_congr
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    exact scale p.1 hx p.2 hy
  ext d
  constructor
  · intro hd
    obtain ⟨value, small⟩ := mem_filter.mp hd
    rw [spectrum] at value
    obtain ⟨t,ht,rfl⟩ := mem_image.mp value
    rw [multiplicity A f k hk scale,card_map] at small
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,small⟩,rfl⟩
  · intro hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨value,small⟩ := mem_filter.mp ht
    apply mem_filter.mpr
    constructor
    · rw [spectrum]
      exact mem_image.mpr ⟨t,value,rfl⟩
    · rwa [multiplicity A f k hk scale,card_map]

theorem rare_card (A : Finset Plane) (f : Plane ↪ Plane) (k : ℝ) (hk : 0 < k)
    (scale : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = k*dist x y) :
    (rareDistances (A.map f)).card = (rareDistances A).card := by
  classical
  rw [rare_map A f k hk scale,card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hk.ne' h)]

end Erdos132.RareSimilarity
#print axioms Erdos132.RareSimilarity.multiplicity
#print axioms Erdos132.RareSimilarity.rare_map
#print axioms Erdos132.RareSimilarity.rare_card

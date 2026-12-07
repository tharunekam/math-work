import ShapeNormalization
import FrequencyBudget

namespace Erdos132.ShapeRareDistances

open ShapeField (Site lengthSq)
open ShapeConstruction (squaredPalette)
open ShapeNormalization (ratios)
open ShapeDimension (rankOf)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (p : Plane) : Site := (p 0,p 1)

theorem point_injective : Function.Injective point := by
  intro p q eq
  ext i
  fin_cases i
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

theorem squared_len (p q : Plane) : lengthSq (point p) (point q)=dist p q^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs] <;> rfl

noncomputable def physicalRatio (A : Finset Plane) (p q : Plane) : Finset ℝ :=
  A.offDiag.image (fun e => (dist e.1 e.2)^2/(dist p q)^2)

/-- The normalized field really is the field of the original Euclidean distances. -/
theorem actual_ratios (A : Finset Plane) (p q : Plane) :
    ratios (A.image point) (point p) (point q)=physicalRatio A p q := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨x,y⟩,off,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hx,hy,xy⟩ := Finset.mem_offDiag.mp off
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,fun eq => xy (congrArg point eq)⟩,?_⟩
    simp only [squared_len]
  · intro hd
    obtain ⟨⟨u,v⟩,off,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,ne⟩ := Finset.mem_offDiag.mp off
    refine Finset.mem_image.mpr ⟨lengthSq (point u) (point v),Finset.mem_image.mpr
      ⟨(point u,point v),Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ hu,Finset.mem_image_of_mem _ hv,
      fun eq => ne (point_injective eq)⟩,rfl⟩,?_⟩
    simp only [squared_len]

theorem cardinal (A : Finset Plane) :
    (squaredPalette (A.image point)).card ≤ (A.offDiag.image (fun e => dist e.1 e.2)).card := by
  classical
  let D := A.offDiag.image (fun e => dist e.1 e.2)
  have sub : squaredPalette (A.image point)⊆D.image (fun z => z^2) := by
    intro d hd
    obtain ⟨⟨x,y⟩,off,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,hy,xy⟩ := Finset.mem_offDiag.mp off
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨dist u v,Finset.mem_image.mpr
      ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,fun eq => xy (congrArg point eq)⟩,rfl⟩,(squared_len u v).symm⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem shape_bound (A : Finset Plane) {p q : Plane} (hp : p∈A) (hq : q∈A) (apart : p≠q) :
    (rankOf (physicalRatio A p q)+3)^2≤8*(A.offDiag.image (fun e => dist e.1 e.2)).card+1 := by
  have prior := ShapeNormalization.arbitrary_shape (A.image point)
    (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
    (show point p≠point q from fun eq => apart (point_injective eq))
  rw [actual_ratios] at prior
  have bound := cardinal A
  omega

theorem two_rare_of_shape (A : Finset Plane) {p q : Plane} (hp : p∈A) (hq : q∈A)
    (apart : p≠q) (rank : 8*(A.card/2)+1 < (rankOf (physicalRatio A p q)+3)^2) :
    2≤(rareDistances A).card := by
  have htwo : 2≤A.card := Finset.one_lt_card.mpr ⟨p,hp,q,hq,apart⟩
  have lower := shape_bound A hp hq apart
  have cap := FrequencyBudget.distinct_lt_rare_add_half A htwo
  omega

#print axioms actual_ratios
#print axioms shape_bound
#print axioms two_rare_of_shape

end Erdos132.ShapeRareDistances

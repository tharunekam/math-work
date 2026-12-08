import ThreeSpokeDensity

namespace Erdos132.ThreeSpokeDensity
open Finset OMA.S_erdos_132
open scoped Classical
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original global unordered counts of three frequent radii identify
a region with a strict inter-child ordered-edge surplus. -/
theorem rich_region {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (P : Finset ℝ) (three : P.card=3)
    (abundant : ∀r∈P,A.card<pairMultiplicity A r)
    (stay : ∀x∈A,∀y∈A,dist x y∈P→region x=region y) :
    ∃j∈A.image region,
      let S := A.filter (fun x=>region x=j)
      6*S.card<(S.offDiag.filter (fun e=>dist e.1 e.2∈P)).card := by
  classical
  let C (j : ι) := A.filter (fun x=>region x=j)
  let E (S : Finset Plane) := S.offDiag.filter (fun e=>dist e.1 e.2∈P)
  let I := A.image region
  have parts : A.card=∑j∈I,(C j).card := card_eq_sum_card_image region A
  have cell (j : ι) : (E A).filter (fun e=>region e.1=j)=E (C j) := by
    ext e
    constructor
    · intro h
      obtain ⟨he,xj⟩ := mem_filter.mp h
      obtain ⟨members,r⟩ := mem_filter.mp he
      obtain ⟨x,y,ne⟩ := mem_offDiag.mp members
      have yj := (stay _ x _ y r).symm.trans xj
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_filter.mpr ⟨x,xj⟩,mem_filter.mpr ⟨y,yj⟩,ne⟩,r⟩
    · intro h
      obtain ⟨members,r⟩ := mem_filter.mp h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp members
      obtain ⟨x,xj⟩ := mem_filter.mp hx
      obtain ⟨y,_⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨x,y,ne⟩,r⟩,xj⟩
  have edgeparts : (E A).card=∑j∈I,(E (C j)).card := by
    calc
      (E A).card = ∑j∈I,((E A).filter (fun e=>region e.1=j)).card :=
        card_eq_sum_card_fiberwise (fun e he=>mem_image_of_mem region
          (mem_offDiag.mp (mem_filter.mp he).1).1)
      _ = _ := sum_congr rfl (fun j _=>congrArg Finset.card (cell j))
  have lower : 3*(A.card+1)≤∑r∈P,pairMultiplicity A r := by
    calc
      3*(A.card+1) = ∑_r∈P,(A.card+1) := by simp [three]
      _ ≤ _ := sum_le_sum (fun r hr=>abundant r hr)
  have total := ordered_mass A P
  change 2*(∑r∈P,pairMultiplicity A r)≤(E A).card at total
  by_contra no
  have per (j : ι) (hj : j∈I) : (E (C j)).card≤6*(C j).card :=
    le_of_not_gt (fun gt=>no ⟨j,hj,gt⟩)
  have upper : (E A).card≤6*A.card := by
    calc
      (E A).card = ∑j∈I,(E (C j)).card := edgeparts
      _ ≤ ∑j∈I,6*(C j).card := sum_le_sum per
      _ = 6*A.card := by rw [←mul_sum,←parts]
  omega

#print axioms rich_region
end Erdos132.ThreeSpokeDensity

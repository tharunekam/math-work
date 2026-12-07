import ShapeRareDistances

namespace Erdos132.IntrinsicShape

open ShapeDimension (rankOf)
open ShapeRareDistances (Plane physicalRatio)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def quotientPalette (S : Finset ℝ) : Finset ℝ :=
  S.biUnion (fun a => S.image (fun b => a/b))

noncomputable def divideBy (S : Finset ℝ) (r : ℝ) : Finset ℝ := S.image (fun a => a/r)

theorem sameField (S : Finset ℝ) {r : ℝ} (mem : r∈S) (positive : r≠0) :
    Subfield.closure (quotientPalette S : Set ℝ) =
    Subfield.closure (divideBy S r : Set ℝ) := by
  classical
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    intro z hz
    obtain ⟨a,ha,hit⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hit
    let K := Subfield.closure (divideBy S r : Set ℝ)
    have ua : a/r∈K := Subfield.subset_closure (Finset.mem_image_of_mem _ ha)
    have ub : b/r∈K := Subfield.subset_closure (Finset.mem_image_of_mem _ hb)
    have id : (a/r)/(b/r)=a/b := by
      by_cases e : b=0
      · simp [e]
      · field_simp [positive,e]
    rw [←id]
    exact K.div_mem ua ub
  · apply Subfield.closure_le.mpr
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Subfield.subset_closure (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image_of_mem _ mem⟩)

noncomputable def squares (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun e => dist e.1 e.2 ^ 2)

/-- The intrinsic shape rank does not require choosing either vertex of a frame. -/
noncomputable def rank (A : Finset Plane) : ℕ := rankOf (quotientPalette (squares A))

theorem equals_anchor (A : Finset Plane) {p q : Plane} (hp : p∈A) (hq : q∈A) (apart : p≠q) :
    rank A=rankOf (physicalRatio A p q) := by
  have present : (dist p q)^2∈squares A := Finset.mem_image.mpr
    ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,apart⟩,rfl⟩
  have nonzero : dist p q ^ 2≠0 := pow_ne_zero 2 (dist_ne_zero.mpr apart)
  have eq : divideBy (squares A) ((dist p q)^2)=physicalRatio A p q := by
    unfold divideBy squares physicalRatio
    rw [Finset.image_image] <;> rfl
  unfold rank rankOf
  rw [sameField (squares A) present nonzero,eq]

theorem bound (A : Finset Plane) (two : 2≤A.card) :
    (rank A+3)^2 ≤ 8*(A.offDiag.image (fun e => dist e.1 e.2)).card+1 := by
  obtain ⟨p,hp,q,hq,apart⟩ := Finset.one_lt_card.mp two
  rw [equals_anchor A hp hq apart]
  exact ShapeRareDistances.shape_bound A hp hq apart

theorem two_rare (A : Finset Plane) (two : 2≤A.card)
    (high : 8*(A.card/2)+1<(rank A+3)^2) : 2≤(rareDistances A).card := by
  obtain ⟨p,hp,q,hq,apart⟩ := Finset.one_lt_card.mp two
  rw [equals_anchor A hp hq apart] at high
  exact ShapeRareDistances.two_rare_of_shape A hp hq apart high

theorem counterexample_rank (A : Finset Plane) (two : 2≤A.card) (few : (rareDistances A).card≤1) :
    (rank A+3)^2≤8*(A.card/2)+1 := by
  by_contra! high
  have good := two_rare A two high
  omega

#print axioms sameField
#print axioms equals_anchor
#print axioms bound
#print axioms two_rare
#print axioms counterexample_rank

end Erdos132.IntrinsicShape

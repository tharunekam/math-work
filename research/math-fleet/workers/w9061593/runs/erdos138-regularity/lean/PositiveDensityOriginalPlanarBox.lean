import CompleteVariableStepPlanarBoxes
import SelectPositiveOriginalBox

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The actual two-dimensional partition yields one physical box
carrying the original global marked density. Horizontal and vertical
widths can vary, and no density is charged for their terminal cells. -/
theorem positive_density_original_planar_box {p H : ℕ} [Fact p.Prime]
    (P : OrdinaryAPPartition H) (hp : 0<H) (q : ZMod p)
    (nz : ∀ c, (P.stride c:ZMod p)*q≠0) (L : ℕ) (lp : 0<L) (fit : L≤p)
    (A : Finset (Fin H × ZMod p)) {δ : ℝ} (mass : δ*((H*p:ℕ):ℝ)≤A.card) :
    ∃ (c : P.Label) (y : ZMod p) (n : ℕ), L≤n ∧ n<2*L ∧
      δ*((P.length c*n:ℕ):ℝ) ≤ ((univ.filter (fun z : Fin (P.length c) × Fin n =>
        (P.index ⟨c,z.1⟩,y+z.2.val • ((P.stride c:ZMod p)*q)) ∈ A)).card:ℝ) := by
  classical
  obtain ⟨len,shape,all⟩ := complete_variable_step_planar_boxes P q nz L lp fit
  let I := P.Label × Fin (p/L)
  let B (i : I) := Fin (P.length i.1) × Fin (len i.1 i.2)
  let Site := (c : P.Label) × (Fin (P.length c) × ((v : Fin (p/L)) × Fin (len c v)))
  let pack : ((i : I) × B i) ≃ Site :=
    { toFun := fun z => ⟨z.1.1,z.2.1,z.1.2,z.2.2⟩,
      invFun := fun z => ⟨⟨z.1,z.2.2.1⟩,z.2.1,z.2.2.2⟩,
      left_inv := by rintro ⟨⟨c,v⟩,j,k⟩; rfl,
      right_inv := by rintro ⟨c,j,v,k⟩; rfl }
  let base (c : P.Label) (v : Fin (p/L)) := ((P.stride c:ZMod p)*q)*((v.val*L:ℕ):ZMod p)
  let place (z : (i : I) × B i) := (P.index ⟨z.1.1,z.2.1⟩,
    base z.1.1 z.1.2+z.2.2.val • ((P.stride z.1.1:ZMod p)*q))
  have bij : Function.Bijective place := all.comp pack.bijective
  have blocks : 0<p/L := (Nat.le_div_iff_mul_le lp).mpr (by simpa using fit)
  letI : Nonempty I := ⟨⟨(P.index.symm ⟨0,hp⟩).1,⟨0,blocks⟩⟩⟩
  have total : δ*(Fintype.card (Fin H × ZMod p):ℝ)≤A.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card] using mass
  obtain ⟨⟨c,v⟩,dense⟩ := select_positive_original_box B place bij A total
  refine ⟨c,base c v,len c v,(shape c v).1,(shape c v).2,?_⟩
  simpa only [B,place,Fintype.card_prod,Fintype.card_fin] using dense

end E138Regularity.PhysicalProbeSampling

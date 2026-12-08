import SimultaneousInheritedPlanarFreeze
import SelectPositiveOriginalBox

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Choose, inside the fully inherited, common-stride frozen partition,
one genuine physical rectangle retaining the parent marked density.
Variable choices of the strata cannot bias this original-site density. -/
theorem positive_inherited_frozen_planar_cell_of_curvature {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (a b : I → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H W K : ℕ)
    (qp : 0<Q) (jp : 0<J) (lp : 0<L) (hp : 0<H) (wp : 0<W)
    (supply : ∃ r : ℕ, 0<r ∧ r≤K ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹)
    (S : Finset (Fin H × Fin W)) {δ : ℝ} (mass : δ*((H*W:ℕ):ℝ)≤S.card) :
    let n := Fintype.card I
    Q^n*J≤M → K*M≤H →
    (Q^n*K)*L≤W → Q^n<p → K<p →
    ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^n*(2*Real.pi*(U:ℝ)⁻¹))≤1 →
    ∃ (P : OrdinaryAPPartition H) (c : P.Label) (V : OrdinaryAPPartition W) (v : V.Label),
      0<P.stride c ∧ P.stride c≤Q^n*K ∧ J≤P.length c ∧ P.length c<2*J ∧
      (P.stride c:ZMod p)*q≠0 ∧ V.stride v=P.stride c ∧ L≤V.length v ∧ V.length v<2*L ∧
      (∀ i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1) ∧
      δ*((P.length c*V.length v:ℕ):ℝ)≤((univ.filter (fun z : Fin (P.length c) × Fin (V.length v) =>
        (P.index ⟨c,z.1⟩,V.index ⟨v,z.2⟩) ∈ S)).card:ℝ) := by
  classical
  intro n inner outer vertical small coarseSmall budget
  obtain ⟨P,V,hShape,vShape,flat,all⟩ := simultaneous_inherited_planar_freeze_of_curvature a b q qn Q U M J L H W K
    qp jp lp supply inner outer vertical small coarseSmall budget
  let Index := (c : P.Label) × (V c).Label
  let B (i : Index) := Fin (P.length i.1) × Fin ((V i.1).length i.2)
  let Site := (c : P.Label) × (Fin (P.length c) × ((v : (V c).Label) × Fin ((V c).length v)))
  let pack : ((i : Index) × B i) ≃ Site :=
    { toFun := fun z => ⟨z.1.1,z.2.1,z.1.2,z.2.2⟩
      invFun := fun z => ⟨⟨z.1,z.2.2.1⟩,z.2.1,z.2.2.2⟩
      left_inv := by rintro ⟨⟨c,v⟩,j,k⟩; rfl
      right_inv := by rintro ⟨c,j,v,k⟩; rfl }
  let place (z : (i : Index) × B i) := (P.index ⟨z.1.1,z.2.1⟩,(V z.1.1).index ⟨z.1.2,z.2.2⟩)
  have bij : Function.Bijective place := all.comp pack.bijective
  let ctr := (P.index.symm ⟨0,hp⟩).1
  letI : Nonempty Index := ⟨⟨ctr,((V ctr).index.symm ⟨0,wp⟩).1⟩⟩
  have vol : δ*(Fintype.card (Fin H × Fin W):ℝ)≤S.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using mass
  obtain ⟨⟨c,v⟩,good⟩ := select_positive_original_box B place bij S vol
  obtain ⟨pos,stepCap,wlo,whi,nz⟩ := hShape c
  obtain ⟨same,hlo,hhi⟩ := vShape c v
  refine ⟨P,c,V c,v,pos,stepCap,wlo,whi,nz,same,hlo,hhi,flat c,?_⟩
  simpa only [B,place,Fintype.card_prod,Fintype.card_fin] using good

/-- Choose, inside the fully inherited, common-stride frozen partition,
one genuine physical rectangle retaining the parent marked density.
Variable choices of the strata cannot bias this original-site density. -/
theorem positive_inherited_frozen_planar_cell {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (a b : I → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H W : ℕ)
    (qp : 0<Q) (up : 0<U) (jp : 0<J) (lp : 0<L) (hp : 0<H) (wp : 0<W)
    (S : Finset (Fin H × Fin W)) {δ : ℝ} (mass : δ*((H*W:ℕ):ℝ)≤S.card) :
    let n := Fintype.card I
    Q^n*J≤M → U^simultaneousSquareBudget n*M≤H →
    (Q^n*U^simultaneousSquareBudget n)*L≤W → Q^n<p → U^simultaneousSquareBudget n<p →
    ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^n*(2*Real.pi*(U:ℝ)⁻¹))≤1 →
    ∃ (P : OrdinaryAPPartition H) (c : P.Label) (V : OrdinaryAPPartition W) (v : V.Label),
      0<P.stride c ∧ P.stride c≤Q^n*U^simultaneousSquareBudget n ∧ J≤P.length c ∧ P.length c<2*J ∧
      (P.stride c:ZMod p)*q≠0 ∧ V.stride v=P.stride c ∧ L≤V.length v ∧ V.length v<2*L ∧
      (∀ i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1) ∧
      δ*((P.length c*V.length v:ℕ):ℝ)≤((univ.filter (fun z : Fin (P.length c) × Fin (V.length v) =>
        (P.index ⟨c,z.1⟩,V.index ⟨v,z.2⟩) ∈ S)).card:ℝ) := by
  exact positive_inherited_frozen_planar_cell_of_curvature a b q qn Q U M J L H W
    (U^simultaneousSquareBudget (Fintype.card I)) qp jp lp hp wp (physical_square_rank_step_finite b q U up) S mass

end E138Regularity.PhysicalProbeSampling

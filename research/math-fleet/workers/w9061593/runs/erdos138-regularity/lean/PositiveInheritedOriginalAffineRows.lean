import PositiveInheritedFrozenPlanarCell
import AbsoluteRowsOnInheritedPlanarCells

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A positive inherited rectangle with simultaneous affine laws for every
output coordinate on its actual marked rows. The marks being counted
belong to the chosen original chart package. -/
theorem positive_inherited_original_affine_rows_of_curvature {p pOut m H W : ℕ} [Fact p.Prime] {I : Type*}
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → I → ZMod pOut) (axes : List (Equiv.Perm (Fin 1)))
    (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p I pOut) (g : c.genuine A F axes v r)
    (X : Fin H → Fin 1 → ZMod p) (y₀ q : ZMod p) (qn : q≠0)
    (S : Finset (Fin H × Fin W)) (realSites : ∀ w ∈ S, (X w.1,y₀+w.2.val • q) ∈ c.sites)
    (a b : Fin m → ZMod p) (dictionary : ∀ t z, (X t,z) ∈ c.sites →
      ∀ χ ∈ c.generators (X t-c.origin), ∃ i, AddChar.zmodAddEquiv.symm χ=a i+t.val • b i)
    (C U : I → ZMod pOut) (anchor : ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights A c.origin →
      F c.origin (y₀+k.val • q)=C+k.val • U)
    (Q T M J L K : ℕ) (qp : 0<Q) (jp : 0<J) (lp : 2≤L) (hp : 0<H) (wp : 0<W)
    (supply : ∃ n : ℕ, 0<n ∧ n≤K ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((n:ZMod p)*b i) ((n:ZMod p)*q)-1‖≤2*Real.pi*(T:ℝ)⁻¹)
    {δ : ℝ} (parentMass : δ*((H*W:ℕ):ℝ)≤S.card)
    (inner : Q^m*J≤M) (outer : K*M≤H)
    (vertical : (Q^m*K)*L≤W)
    (small : Q^m<p) (coarseSmall : K<p)
    (budget : ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1) :
    ∃ (P : OrdinaryAPPartition H) (u : P.Label) (V : OrdinaryAPPartition W) (w : V.Label)
      (marks : Finset (Fin (P.length u) × Fin (V.length w))),
      0<P.stride u ∧ P.stride u≤Q^m*K ∧
      J≤P.length u ∧ P.length u<2*J ∧ (P.stride u:ZMod p)*q≠0 ∧ V.stride w=P.stride u ∧
      L≤V.length w ∧ V.length w<2*L ∧
      δ*((P.length u*V.length w:ℕ):ℝ)≤marks.card ∧
      (∀ z, z ∈ marks ↔ (P.index ⟨u,z.1⟩,V.index ⟨w,z.2⟩) ∈ S) ∧
      (∀ z ∈ marks, (X (P.index ⟨u,z.1⟩),y₀+(V.index ⟨w,z.2⟩).val • q) ∈ c.sites) ∧
      ∀ j : Fin (P.length u), ∃ A₀ A₁ : I → ZMod pOut, ∀ k : Fin (V.length w),
        (j,k) ∈ marks → F (X (P.index ⟨u,j⟩)) (y₀+(V.index ⟨w,k⟩).val • q)=A₀+k.val • A₁ := by
  classical
  obtain ⟨P,u,V,w,pos,stepCap,wlo,whi,nz,same,hlo,hhi,flat,dense⟩ :=
    positive_inherited_frozen_planar_cell_of_curvature a b q qn Q T M J L H W K qp jp (by omega) hp wp supply S parentMass
      (by simpa only [Fintype.card_fin] using inner) (by simpa only [Fintype.card_fin] using outer)
      (by simpa only [Fintype.card_fin] using vertical) (by simpa only [Fintype.card_fin] using small)
      (by simpa only [Fintype.card_fin] using coarseSmall) (by simpa only [Fintype.card_fin] using budget)
  let marks := univ.filter (fun z : Fin (P.length u) × Fin (V.length w) =>
    (P.index ⟨u,z.1⟩,V.index ⟨w,z.2⟩) ∈ S)
  have exactMarks (z) : z ∈ marks ↔ (P.index ⟨u,z.1⟩,V.index ⟨w,z.2⟩) ∈ S :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have realMarks (z) (hz : z ∈ marks) :=
    realSites (P.index ⟨u,z.1⟩,V.index ⟨w,z.2⟩) ((exactMarks z).mp hz)
  refine ⟨P,u,V,w,marks,pos,by simpa only [Fintype.card_fin] using stepCap,wlo,whi,nz,same,hlo,hhi,
    dense,exactMarks,realMarks,?_⟩
  intro j
  obtain ⟨A₀,A₁,rows⟩ := absolute_rows_on_inherited_planar_cells A F axes v r c g P u j V w same
    a b q y₀ L (lp.trans hlo) hhi.le (X (P.index ⟨u,j⟩)) (dictionary (P.index ⟨u,j⟩))
    (fun i k => flat i j k) C U anchor
  exact ⟨A₀,A₁,fun k hk => rows k (realMarks (j,k) hk)⟩

/-- A positive inherited rectangle with simultaneous affine laws for every
output coordinate on its actual marked rows. The marks being counted
belong to the chosen original chart package. -/
theorem positive_inherited_original_affine_rows {p pOut m H W : ℕ} [Fact p.Prime] {I : Type*}
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → I → ZMod pOut) (axes : List (Equiv.Perm (Fin 1)))
    (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p I pOut) (g : c.genuine A F axes v r)
    (X : Fin H → Fin 1 → ZMod p) (y₀ q : ZMod p) (qn : q≠0)
    (S : Finset (Fin H × Fin W)) (realSites : ∀ w ∈ S, (X w.1,y₀+w.2.val • q) ∈ c.sites)
    (a b : Fin m → ZMod p) (dictionary : ∀ t z, (X t,z) ∈ c.sites →
      ∀ χ ∈ c.generators (X t-c.origin), ∃ i, AddChar.zmodAddEquiv.symm χ=a i+t.val • b i)
    (C U : I → ZMod pOut) (anchor : ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights A c.origin →
      F c.origin (y₀+k.val • q)=C+k.val • U)
    (Q T M J L : ℕ) (qp : 0<Q) (up : 0<T) (jp : 0<J) (lp : 2≤L) (hp : 0<H) (wp : 0<W)
    {δ : ℝ} (parentMass : δ*((H*W:ℕ):ℝ)≤S.card)
    (inner : Q^m*J≤M) (outer : T^simultaneousSquareBudget m*M≤H)
    (vertical : (Q^m*T^simultaneousSquareBudget m)*L≤W)
    (small : Q^m<p) (coarseSmall : T^simultaneousSquareBudget m<p)
    (budget : ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1) :
    ∃ (P : OrdinaryAPPartition H) (u : P.Label) (V : OrdinaryAPPartition W) (w : V.Label)
      (marks : Finset (Fin (P.length u) × Fin (V.length w))),
      0<P.stride u ∧ P.stride u≤Q^m*T^simultaneousSquareBudget m ∧
      J≤P.length u ∧ P.length u<2*J ∧ (P.stride u:ZMod p)*q≠0 ∧ V.stride w=P.stride u ∧
      L≤V.length w ∧ V.length w<2*L ∧
      δ*((P.length u*V.length w:ℕ):ℝ)≤marks.card ∧
      (∀ z, z ∈ marks ↔ (P.index ⟨u,z.1⟩,V.index ⟨w,z.2⟩) ∈ S) ∧
      (∀ z ∈ marks, (X (P.index ⟨u,z.1⟩),y₀+(V.index ⟨w,z.2⟩).val • q) ∈ c.sites) ∧
      ∀ j : Fin (P.length u), ∃ A₀ A₁ : I → ZMod pOut, ∀ k : Fin (V.length w),
        (j,k) ∈ marks → F (X (P.index ⟨u,j⟩)) (y₀+(V.index ⟨w,k⟩).val • q)=A₀+k.val • A₁ := by
  exact positive_inherited_original_affine_rows_of_curvature A F axes v r c g X y₀ q qn S realSites a b dictionary
    C U anchor Q T M J L (T^simultaneousSquareBudget m) qp jp lp hp wp (physical_square_rank_step m b q T up)
    parentMass inner outer vertical small coarseSmall budget

end E138Regularity.PhysicalProbeSampling

import DisjointFrozenPlanarRows

open E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A bounded curvature step may be transported to an arbitrary
finite set of original frequency labels without changing the bound. -/
theorem physical_square_rank_step_finite {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (b : I → ZMod p) (q : ZMod p) (U : ℕ) (up : 0<U) :
    ∃ r : ℕ, 0<r ∧ r≤U^simultaneousSquareBudget (Fintype.card I) ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹ := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨r,rp,rc,good⟩ := physical_square_rank_step _ (fun j => b (e.symm j)) q U up
  exact ⟨r,rp,rc,fun i => by simpa only [Equiv.symm_apply_apply] using good (e i)⟩

/-- One bounded ordinary horizontal refinement freezes any finite
family of original frequencies, with a different local stride allowed
in each coarse block. Applying that same stride to the inherited
height interval is a bijection on every original rectangular site. -/
theorem simultaneous_inherited_planar_freeze_of_curvature {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (a b : I → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H W K : ℕ)
    (qp : 0<Q) (jp : 0<J) (lp : 0<L)
    (supply : ∃ r : ℕ, 0<r ∧ r≤K ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹) :
    let n := Fintype.card I
    Q^n*J≤M → K*M≤H →
    (Q^n*K)*L≤W → Q^n<p → K<p →
    ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^n*(2*Real.pi*(U:ℝ)⁻¹))≤1 →
    ∃ (P : OrdinaryAPPartition H) (V : P.Label → OrdinaryAPPartition W),
      (∀ c, 0<P.stride c ∧ P.stride c≤Q^n*K ∧
        J≤P.length c ∧ P.length c<2*J ∧ (P.stride c:ZMod p)*q≠0) ∧
      (∀ c v, (V c).stride v=P.stride c ∧ L≤(V c).length v ∧ (V c).length v<2*L) ∧
      (∀ c i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1) ∧
      let Site := (c : P.Label) × (Fin (P.length c) × ((v : (V c).Label) × Fin ((V c).length v)))
      Function.Bijective (fun z : Site => (P.index ⟨z.1,z.2.1⟩,(V z.1).index z.2.2)) := by
  classical
  intro n inner outer vertical small coarseSmall budget
  let e := Fintype.equivFin I
  obtain ⟨r,rp,rc,good⟩ := supply
  obtain ⟨P,all⟩ := bounded_disjoint_frozen_planar_rows_of_curvature n (fun i => a (e.symm i))
    (fun i => b (e.symm i)) q qn Q U M J L H K qp jp
    ⟨r,rp,rc,fun i => good (e.symm i)⟩ inner outer small coarseSmall budget
  have room (c : P.Label) : P.stride c*L≤W := (Nat.mul_le_mul_right L (all c).2.1).trans vertical
  choose V shape using fun c : P.Label => exists_ordinary_ap_partition (all c).1 lp (room c)
  refine ⟨P,V,?_,shape,?_,?_⟩
  · intro c
    obtain ⟨pos,cap,lo,hi,nz,_⟩ := all c
    exact ⟨pos,cap,lo,hi,nz⟩
  · intro c i t k
    obtain ⟨_,_,_,_,_,flat⟩ := all c
    simpa only [Equiv.symm_apply_apply] using flat (e i) t k
  intro Site
  constructor
  · rintro ⟨c,t,v⟩ ⟨d,s,w⟩ eq
    have h : (⟨c,t⟩ : (i : P.Label) × Fin (P.length i))=⟨d,s⟩ :=
      P.index.injective (congrArg Prod.fst eq)
    cases h
    have h' := (V c).index.injective (congrArg Prod.snd eq)
    cases h'
    rfl
  · rintro ⟨x,y⟩
    obtain ⟨⟨c,t⟩,hx⟩ := P.index.surjective x
    obtain ⟨v,hv⟩ := (V c).index.surjective y
    exact ⟨⟨c,t,v⟩,Prod.ext hx hv⟩

/-- One bounded ordinary horizontal refinement freezes any finite
family of original frequencies, with a different local stride allowed
in each coarse block. Applying that same stride to the inherited
height interval is a bijection on every original rectangular site. -/
theorem simultaneous_inherited_planar_freeze {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (a b : I → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H W : ℕ)
    (qp : 0<Q) (up : 0<U) (jp : 0<J) (lp : 0<L) :
    let n := Fintype.card I
    Q^n*J≤M → U^simultaneousSquareBudget n*M≤H →
    (Q^n*U^simultaneousSquareBudget n)*L≤W → Q^n<p → U^simultaneousSquareBudget n<p →
    ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^n*(2*Real.pi*(U:ℝ)⁻¹))≤1 →
    ∃ (P : OrdinaryAPPartition H) (V : P.Label → OrdinaryAPPartition W),
      (∀ c, 0<P.stride c ∧ P.stride c≤Q^n*U^simultaneousSquareBudget n ∧
        J≤P.length c ∧ P.length c<2*J ∧ (P.stride c:ZMod p)*q≠0) ∧
      (∀ c v, (V c).stride v=P.stride c ∧ L≤(V c).length v ∧ (V c).length v<2*L) ∧
      (∀ c i (t : Fin (P.length c)) (k : Fin (2*L)),
        ‖AddChar.zmodAddEquiv (a i+(P.index ⟨c,t⟩).val • b i)
          (k.val • ((P.stride c:ZMod p)*q))-1‖≤1) ∧
      let Site := (c : P.Label) × (Fin (P.length c) × ((v : (V c).Label) × Fin ((V c).length v)))
      Function.Bijective (fun z : Site => (P.index ⟨z.1,z.2.1⟩,(V z.1).index z.2.2)) := by
  exact simultaneous_inherited_planar_freeze_of_curvature a b q qn Q U M J L H W
    (U^simultaneousSquareBudget (Fintype.card I)) qp jp lp (physical_square_rank_step_finite b q U up)

end E138Regularity.PhysicalProbeSampling

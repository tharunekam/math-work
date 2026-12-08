import SharpPhysicalTaylorSteps
import DisjointFrozenPlanarRows

open E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Freeze all true inherited original frequencies on a disjoint physical
rectangle partition with a dimension-quadratic logarithmic stride bound.
The actual horizontal and vertical reindexing is a bijection even on
sites outside the retained marked package. -/
theorem sharp_simultaneous_inherited_planar_freeze {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (a b : I → ZMod p) (q : ZMod p) (qn : q≠0) (Q U M J L H W : ℕ)
    (qp : 0<Q) (up : 0<U) (jp : 0<J) (lp : 0<L) :
    let n := Fintype.card I
    Q^n*J≤M → originalTaylorHorizon n U*M≤H →
    (Q^n*originalTaylorHorizon n U)*L≤W → Q^n<p → originalTaylorHorizon n U<p →
    ((2*L:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*L:ℕ):ℝ))*((Q:ℝ)^n*(2*Real.pi*(U:ℝ)⁻¹))≤1 →
    ∃ (P : OrdinaryAPPartition H) (V : P.Label → OrdinaryAPPartition W),
      (∀ c, 0<P.stride c ∧ P.stride c≤Q^n*originalTaylorHorizon n U ∧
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
  obtain ⟨P,all⟩ := bounded_disjoint_frozen_planar_rows_of_curvature n (fun i => a (e.symm i))
    (fun i => b (e.symm i)) q qn Q U M J L H (originalTaylorHorizon n U) qp jp
    (sharp_physical_square_rank_step n (fun i => b (e.symm i)) q U up) inner outer small coarseSmall budget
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

end E138Regularity.PhysicalProbeSampling

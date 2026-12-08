import SharpPhysicalTaylorSteps
import SimultaneousInheritedPlanarFreeze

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
  let e := Fintype.equivFin I
  obtain ⟨r,rp,rc,good⟩ := sharp_physical_square_rank_step (Fintype.card I) (fun i => b (e.symm i)) q U up
  exact simultaneous_inherited_planar_freeze_of_curvature a b q qn Q U M J L H W
    (originalTaylorHorizon (Fintype.card I) U) qp jp lp
    ⟨r,rp,rc,fun i => by simpa only [Equiv.symm_apply_apply] using good (e i)⟩

end E138Regularity.PhysicalProbeSampling

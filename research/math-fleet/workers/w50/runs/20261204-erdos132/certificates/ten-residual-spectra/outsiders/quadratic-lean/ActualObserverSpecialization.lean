import PhysicalCoefficientOrder

namespace Erdos132.PhysicalCoefficientOrder

/-- In one concrete subring of the actual reals, simultaneously specialize
every observer radical and every good rational function of the original
real metric parameter. The chosen modular root is the prescribed one. -/
theorem actual_observers (p : ℕ) [Fact p.Prime]
    (m : Polynomial ℤ) (monic : m.Monic)
    (irreducible : Irreducible (m.map (algebraMap ℤ ℚ)))
    (realEval : Polynomial ℚ →+* ℝ) (finiteEval : Polynomial ℤ →+* ZMod p)
    (realRoot : realEval (m.map (algebraMap ℤ ℚ))=0) (finiteRoot : finiteEval m=0)
    (w : Finset ℝ)
    (squares : ∀ y∈w,∃ a b : Polynomial ℤ,finiteEval b≠0 ∧
      y^2=realEval (a.map (algebraMap ℤ ℚ))/realEval (b.map (algebraMap ℤ ℚ))) :
    ∃ (T : Subring ℝ) (ψ : T →+* AlgebraicClosure (ZMod p)),
      (∀ y∈w,y∈T) ∧ ∀ a b : Polynomial ℤ, finiteEval b≠0 →
        ∃ t:T,(t:ℝ)=realEval (a.map (algebraMap ℤ ℚ))/realEval (b.map (algebraMap ℤ ℚ)) ∧
          ψ t = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (finiteEval a/finiteEval b) := by
  classical
  obtain ⟨O,f,hf⟩:=split_order m monic irreducible realEval finiteEval realRoot finiteRoot
  letI : Algebra O ℝ := O.subtype.toAlgebra
  letI : FaithfulSMul O ℝ := (faithfulSMul_iff_algebraMap_injective O ℝ).mpr
    (show Function.Injective (fun v:O => (v:ℝ)) from Subtype.coe_injective)
  have lift_sq : ∀ y∈w,∃ a:O,y^2=algebraMap O ℝ a := by
    intro y hy
    obtain ⟨a,b,good,h⟩:=squares y hy
    obtain ⟨x,physical,_⟩:=hf a b good
    exact ⟨x,h.trans physical.symm⟩
  let S:=Algebra.adjoin O (w : Set ℝ)
  obtain ⟨ψ,hψ⟩:=Erdos132.QuadraticReduction.simultaneous_observers
    (k:=AlgebraicClosure (ZMod p)) f (Erdos132.QuadraticReduction.zmod_surjective f) w lift_sq
  refine ⟨S.toSubring,ψ,?_,?_⟩
  · intro y hy
    exact Algebra.subset_adjoin hy
  · intro a b good
    obtain ⟨x,physical,residue⟩:=hf a b good
    refine ⟨algebraMap O S x,physical,?_⟩
    change ψ (algebraMap O S x)=_
    rw [hψ,residue]

#print axioms actual_observers
end Erdos132.PhysicalCoefficientOrder

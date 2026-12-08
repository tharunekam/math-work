import PoolTruePhysicalFrequencyModels
import OriginalRowAffineOnCommonStep

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- On any common vertical interval where the supplied physical frequency
list has small phases, the entire original marked mixed difference row
uses one affine law. The intercept is allowed to depend on the true row. -/
theorem linearize_true_physical_row {I : Type*} {n p pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod pOut)) (axes : List (Equiv.Perm (Fin (n+1))))
    (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage n p I pOut) (genuine : c.genuine A F axes v r)
    (x : Fin (n+1) → ZMod p) (a q : ZMod p) (K : ℕ) (kp : 2≤K) (J : Finset (Fin K))
    (values : Finset (ZMod p))
    (sites : ∀ j ∈ J, (x,a+j.val • q) ∈ c.sites)
    (dictionary : J.Nonempty → ∀ χ ∈ c.generators (x-c.origin), AddChar.zmodAddEquiv.symm χ ∈ values)
    (frozen : ∀ t ∈ values, ∀ k < K, ‖AddChar.zmodAddEquiv t (k • q)-1‖ ≤ 1) :
    let h := x-c.origin
    ∃ b : I → ZMod pOut, ∀ j ∈ J,
      mixed (fun w => F w (a+j.val • q)) c.origin h=b+j.val • c.vertical h q := by
  classical
  intro h
  by_cases nonempty : J.Nonempty
  · obtain ⟨j₀,hj⟩ := nonempty
    have details := (original_anchored_physical_sites c.origin c.directions c.heights A genuine.2.2.2.1).2.2
    have hb : h ∈ c.directions := ((details x _).mp (sites j₀ hj)).1
    have row (j : Fin K) (hj : j ∈ J) : a+j.val • q ∈ c.heights h := ((details x _).mp (sites j hj)).2
    obtain ⟨_,zero,localLaw,_⟩ := genuine.2.2.1 h hb
    have member (k : ℕ) (hk : k<K) : k • q ∈ complexBohr (c.generators h) 1 := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro χ hc
      simpa only [AddEquiv.apply_symm_apply] using frozen _ (dictionary ⟨j₀,hj⟩ χ hc) k hk
    have first : q ∈ complexBohr (c.generators h) 1 := by simpa using member 1 (by omega)
    exact original_row_affine_on_common_step K a q J
      (fun z => mixed (fun w => F w z) c.origin h) (c.vertical h) (complexBohr (c.generators h) 1)
      zero first member localLaw (fun j hj i hi => genuine.2.2.2.2 h hb _ (row j hj) _ (row i hi))
  · exact ⟨0,fun j hj => (nonempty ⟨j,hj⟩).elim⟩

end E138Regularity.PhysicalProbeSampling

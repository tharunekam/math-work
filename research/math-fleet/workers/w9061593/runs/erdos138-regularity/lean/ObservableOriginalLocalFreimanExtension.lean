import ObservedOriginalFourDifferenceDictionary

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The canonical Freiman extension realizes the differences of every
retained original output. Its physical Bohr generators can all be detected
from the full observed row, prior to any choice of its Freiman support. -/
theorem observable_original_local_freiman_extension {p : ℕ} [Fact p.Prime]
    {V : Type*} [Fintype V] [AddCommGroup V] (S : Finset (ZMod p × V))
    (f : ZMod p → V) (law : IsAddFreimanHom 6 (S.image Prod.fst : Set (ZMod p)) Set.univ f)
    (marked : ∀ x ∈ S, f x.1=x.2) (w : ZMod p × V → ℝ)
    (wp : ∀ x, 0 ≤ w x) (marg : ∀ z, physicalMarkMarginal w z ≤ 1)
    {r ε : ℝ} (rp : 0 < r) (ep : 0 ≤ ε) (tiny : 1024*ε ≤ r^8)
    (dense : r*(p:ℝ) ≤ ∑ x, w x)
    (cut : (∑ x, if x ∈ S then 0 else w x) ≤ 8*ε*(∑ x, w x)) :
    ∃ (Λ : Finset (AddChar (ZMod p) ℂ)) (g : ZMod p → V),
      (Λ.card:ℝ)*r^2 ≤ 1024 ∧ g 0=0 ∧
      (∀ χ ∈ Λ, r^2/128 ≤ ‖fourierCoeff (fun z => (physicalMarkMarginal w z:ℂ)) χ‖) ∧
      (∀ x ∈ complexBohr Λ 1, ∀ y ∈ complexBohr Λ 1, x+y ∈ complexBohr Λ 1 →
        g (x+y)=g x+g y) ∧
      ∀ x ∈ S, ∀ y ∈ S, g (x.1-y.1)=x.2-y.2 := by
  classical
  obtain ⟨Λ,size,amp,four⟩ := observed_original_four_difference_dictionary S w wp marg rp ep tiny dense cut
  let P := S.image Prod.fst
  obtain ⟨z,_⟩ := four 0 (fun χ _ => by simp)
  have ne : P.Nonempty := ⟨z.a.val,z.a.property⟩
  obtain ⟨g,g0,add,diff⟩ := freiman_local_extension P ne f law
  have included : complexBohr Λ 1 ⊆ secondDifference P := by
    intro t ht
    have phase (χ : AddChar (ZMod p) ℂ) (hc : χ ∈ Λ) : 0 ≤ (χ t).re := by
      have v := (Complex.abs_re_le_norm (χ t-1)).trans ((mem_filter.mp ht).2 χ hc)
      rw [Complex.sub_re,Complex.one_re] at v
      linarith only [(abs_le.mp v).1]
    obtain ⟨q,eq⟩ := four t phase
    apply (mem_secondDifference P t).mpr
    refine ⟨⟨q.a.val,q.b.val,q.c.val,q.d.val,q.a.property,q.b.property,q.c.property,q.d.property,?_⟩⟩
    calc
      t=q.input := eq.symm
      _ = _ := by dsimp only [FiberQuad.input]; abel
  refine ⟨Λ,g,size,g0,amp,?_,?_⟩
  · intro x hx y hy hxy
    exact add x (included hx) y (included hy) (included hxy)
  · intro x hx y hy
    rw [diff _ (mem_image_of_mem Prod.fst hx) _ (mem_image_of_mem Prod.fst hy),marked x hx,marked y hy]

end E138Regularity.PhysicalProbeSampling

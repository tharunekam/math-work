import SparseHeightWords

/-! The recoding preserves every pair-sum relation in both directions. -/
namespace DenseSidon.MixedRadix.HeightTags

open Finset

/-- Every additive-energy quadruple survives the recoding, before or after
any deletion of labels. In particular all finite additive energies agree. -/
theorem equal_quadruples (F : Coordinates) (pos : ∀ j, 0<F.q j) (S : Finset ℕ)
    (hS : ∀ p ∈ S, F.valid p) :
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z =>
      word F z.1.1+word F z.1.2=word F z.2.1+word F z.2.2)) =
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z =>
      F.word z.1.1+F.word z.1.2=F.word z.2.1+F.word z.2.2)) := by
  apply Finset.filter_congr
  intro z hz
  obtain ⟨left,right⟩ := Finset.mem_product.mp hz
  obtain ⟨a,b⟩ := Finset.mem_product.mp left
  obtain ⟨c,d⟩ := Finset.mem_product.mp right
  exact collision_iff F pos (hS _ a) (hS _ b) (hS _ c) (hS _ d)

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.equal_quadruples

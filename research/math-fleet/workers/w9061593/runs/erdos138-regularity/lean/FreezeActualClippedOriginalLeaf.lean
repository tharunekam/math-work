import ActualClippedLeafQuarticCorrelation
import ActualQuarticPieceFrozenDiscrepancy

namespace E138Regularity.Higher
open Complex Finset Polynomial OMA.AP4Counting OMA.PhaseComponents
open scoped BigOperators

/-- A genuine long physical signed leaf may be replaced by an exact
partition into original affine progressions; the error is epsilon times
the length of this signed cell. Its two physical modular supports remain
those of the original twice-twisted signal. -/
theorem freeze_actual_clipped_original_leaf {p₀ p₁ p₂ : ℕ} [NeZero p₀] [NeZero p₁]
    (N K₁ K₂ : ℕ) (P₁ : Finset (Option (Fin 3)) → (ZMod p₀)[X])
    (P₂ : Finset (Option (Fin 2)) → (ZMod p₁)[X])
    (degree₁ : ∀ U, (P₁ U).natDegree≤4) (degree₂ : ∀ U, (P₂ U).natDegree≤3)
    (f : ZMod p₀ → ℝ) (hf : ∀ x, |f x|≤1) (χ₁ : AddChar (ZMod p₀) ℂ) (χ₂ : AddChar (ZMod p₁) ℂ)
    (q₁ t₁ : ZMod p₀) (b₁ : Fin 3 → ZMod p₀) (v₁ : Fin 4 → Bool)
    (q₂ t₂ : ZMod p₁) (b₂ : Fin 2 → ZMod p₁) (v₂ : Fin 3 → Bool)
    (π₁ π₂ : ℂ → ℝ) (c₁ : π₁=Complex.re ∨ π₁=Complex.im) (c₂ : π₂=Complex.re ∨ π₂=Complex.im)
    (leaf : Fin N → ZMod p₂) (a₁ d₁ a₀ d₀ : ℤ) (θ φ : ℝ) (u s : ℕ)
    (ε : ℝ) (ep : 0<ε) (eu : ε≤1) (large : 2/ε≤(N:ℝ)^E138Regularity.CubicFreezing.powerBudget 4) :
    let g₁ (y : ZMod p₁) := π₁ (windowExtension K₁ (originalWindowSignal P₁ f χ₁ q₁ t₁ b₁ v₁) y)
    let y (i : Fin N) := originalPhysicalWindowStart t₂ b₂ v₂+q₂*((leaf i).val:ZMod p₁)
    let x (i : Fin N) := originalPhysicalWindowStart t₁ b₁ v₁+q₁*((y i).val:ZMod p₀)
    (∀ i, (leaf i).val<K₂) → (∀ i, (y i).val<K₁) →
    (∀ i, y i=((a₁+d₁*(i.val:ℤ):ℤ):ZMod p₁)) →
    (∀ i, x i=((a₀+d₀*(i.val:ℤ):ℤ):ZMod p₀)) →
    ∃ (I : Type) (_ : Fintype I) (b r len : I → ℕ) (cover : ((i : I) × Fin (len i)) ≃ Fin N),
      (∀ i, 0<r i ∧ 0<len i ∧ (N:ℝ)^E138Regularity.CubicFreezing.powerBudget 4≤(len i:ℝ)) ∧
      (∀ i j, (cover ⟨i,j⟩).val=b i+j.val*r i) ∧
      (∀ i j, x (cover ⟨i,j⟩)=((a₀+d₀*((b i:ℤ)+(j.val:ℤ)*(r i:ℤ)):ℤ):ZMod p₀)) ∧
      ‖∑ i : Fin N, (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (leaf i)):ℂ)*
        quadraticPhase θ φ (u+s*i.val)‖≤(∑ i, |∑ j : Fin (len i), f (x (cover ⟨i,j⟩))|)+ε*(N:ℝ) := by
  intro g₁ y x inside₂ inside₁ affine₁ affine₀
  obtain ⟨Q,dQ,score⟩ := actual_clipped_leaf_quartic_correlation K₁ K₂ P₁ P₂ degree₁ degree₂ f χ₁ χ₂
    q₁ t₁ b₁ v₁ q₂ t₂ b₂ v₂ π₁ π₂ c₁ c₂ leaf Fin.val a₁ d₁ a₀ d₀ θ φ u s inside₂ inside₁ affine₁ affine₀
  obtain ⟨I,inst,b,r,len,cover,shape,coordinates,discrepancy⟩ :=
    actual_quartic_piece_frozen_discrepancy N (fun i => f (x i)) (fun i => hf (x i)) Q dQ ε ep eu large
  refine ⟨I,inst,b,r,len,cover,shape,coordinates,?_,score.trans discrepancy⟩
  intro i j
  rw [affine₀,coordinates]
  push_cast
  rfl

end E138Regularity.Higher

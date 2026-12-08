import ActualClippedQuarticPhase

namespace E138Regularity.Higher
open Complex Finset Polynomial OMA.AP4Counting OMA.PhaseComponents
open scoped BigOperators

/-- On an arbitrary finite signed piece of a genuine terminal grid, the
two pulled-back real components and the terminal quadratic weight together
give a single ordinary quartic correlation of the original signal. The
support and affine-coordinate hypotheses hold pointwise on a physical
signed intersection and allow either direction of its integer stride. -/
theorem actual_clipped_leaf_quartic_correlation {A : Type*} [Fintype A]
    {p₀ p₁ p₂ : ℕ} [NeZero p₀] [NeZero p₁] (K₁ K₂ : ℕ)
    (P₁ : Finset (Option (Fin 3)) → (ZMod p₀)[X]) (P₂ : Finset (Option (Fin 2)) → (ZMod p₁)[X])
    (degree₁ : ∀ U, (P₁ U).natDegree≤4) (degree₂ : ∀ U, (P₂ U).natDegree≤3)
    (f : ZMod p₀ → ℝ) (χ₁ : AddChar (ZMod p₀) ℂ) (χ₂ : AddChar (ZMod p₁) ℂ)
    (q₁ t₁ : ZMod p₀) (b₁ : Fin 3 → ZMod p₀) (v₁ : Fin 4 → Bool)
    (q₂ t₂ : ZMod p₁) (b₂ : Fin 2 → ZMod p₁) (v₂ : Fin 3 → Bool)
    (π₁ π₂ : ℂ → ℝ) (c₁ : π₁=Complex.re ∨ π₁=Complex.im) (c₂ : π₂=Complex.re ∨ π₂=Complex.im)
    (leaf : A → ZMod p₂) (j : A → ℕ) (a₁ d₁ a₀ d₀ : ℤ) (θ φ : ℝ) (u r : ℕ) :
    let g₁ (y : ZMod p₁) := π₁ (windowExtension K₁ (originalWindowSignal P₁ f χ₁ q₁ t₁ b₁ v₁) y)
    let y (i : A) := originalPhysicalWindowStart t₂ b₂ v₂+q₂*((leaf i).val:ZMod p₁)
    let x (i : A) := originalPhysicalWindowStart t₁ b₁ v₁+q₁*((y i).val:ZMod p₀)
    (∀ i, (leaf i).val<K₂) → (∀ i, (y i).val<K₁) →
    (∀ i, y i=((a₁+d₁*(j i:ℤ):ℤ):ZMod p₁)) →
    (∀ i, x i=((a₀+d₀*(j i:ℤ):ℤ):ZMod p₀)) →
    ∃ Q : ℝ[X], Q.natDegree≤4 ∧
      ‖∑ i, (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (leaf i)):ℂ)*
          quadraticPhase θ φ (u+r*j i)‖≤
        ‖∑ i, (f (x i):ℂ)*turn (Q.eval (j i:ℝ))‖ := by
  intro g₁ y x inside₂ inside₁ affine₁ affine₀
  obtain ⟨k₁,one⟩ := real_window_component_kind π₁ c₁
  obtain ⟨k₂,two⟩ := real_window_component_kind π₂ c₂
  obtain ⟨F,degF,outer⟩ := physical_window_phase_on_integer_line P₁ degree₁ χ₁ v₁ a₀ d₀
  obtain ⟨G,degG,inner⟩ := physical_window_phase_on_integer_line P₂ degree₂ χ₂ v₂ a₁ d₁
  have factor (i : A) :
      (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (leaf i)):ℂ)=
        (f (x i):ℂ)*component k₁ (turn (F.eval (j i:ℝ)))*component k₂ (turn (G.eval (j i:ℝ))) := by
    have given : π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (leaf i))=
        (f (x i)*π₁ (originalPhysicalWindowPhase P₁ χ₁ v₁ (x i)))*π₂ (originalPhysicalWindowPhase P₂ χ₂ v₂ (y i)) := by
      simpa only [if_pos (inside₂ i),if_pos (inside₁ i)] using
        exact_two_stage_original_window K₁ K₂ P₁ P₂ f χ₁ χ₂ q₁ t₁ b₁ v₁ q₂ t₂ b₂ v₂ π₁ π₂ c₁ c₂ (leaf i)
    have outerAt : originalPhysicalWindowPhase P₁ χ₁ v₁ (x i)=turn (F.eval (j i:ℝ)) := by
      rw [affine₀ i]
      simpa only [Int.cast_natCast] using outer (j i:ℤ)
    have innerAt : originalPhysicalWindowPhase P₂ χ₂ v₂ (y i)=turn (G.eval (j i:ℝ)) := by
      rw [affine₁ i]
      simpa only [Int.cast_natCast] using inner (j i:ℤ)
    rw [given,Complex.ofReal_mul,Complex.ofReal_mul,one,two,outerAt,innerAt]
  obtain ⟨Q,dQ,retained⟩ := two_components_and_terminal_quadratic (fun i => (f (x i):ℂ)) j
    F G degF (degG.trans (by decide)) k₁ k₂ θ φ u r
  refine ⟨Q,dQ,?_⟩
  simpa only [factor] using retained

end E138Regularity.Higher

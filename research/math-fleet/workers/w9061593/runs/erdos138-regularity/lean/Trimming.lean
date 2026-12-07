import Window

namespace E138Regularity

open Finset

/-- Dropping the first point gives natural positive-index coordinates even
when the first point of a progression is smaller than its common difference. -/
theorem trim_first {M b d m : ℕ} (χ : ℕ → Fin 2) (hm : 1 < m) (hd : 0 < d)
    (fit : ∀ t < m, 1 ≤ b+t*d ∧ b+t*d ≤ M)
    {η θ : ℝ} (hθ : 0 ≤ θ) (margin : 2*θ ≤ η)
    (reserve : 1 ≤ θ * ((m-1 : ℕ) : ℝ))
    (bias : (density χ M + η)*(m:ℝ) ≤
      (((range m).filter fun t => χ (b+t*d) = 0).card : ℝ)) :
    ∃ V : Window M, V.len = m-1 ∧ density χ M + θ ≤ density (V.colour χ) V.len := by
  classical
  let V : Window M := ⟨b,d,m-1,hd,fun t _ ht => fit t (by omega)⟩
  let tail := (Icc 1 (m-1)).filter (fun t => χ (b+t*d) = 0)
  have sub : ((range m).filter fun t => χ (b+t*d) = 0) ⊆ insert 0 tail := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htm,hcol⟩
    by_cases h : t = 0
    · exact mem_insert.mpr (Or.inl h)
    · apply mem_insert.mpr
      right
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := mem_range.mp htm; omega⟩,hcol⟩
  have count : ((range m).filter fun t => χ (b+t*d) = 0).card ≤ tail.card + 1 :=
    (card_le_card sub).trans (card_insert_le _ _)
  have cr : (((range m).filter fun t => χ (b+t*d) = 0).card : ℝ) ≤ (tail.card : ℝ)+1 := by
    exact_mod_cast count
  have hm' : (m:ℝ) = ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (show m = m-1+1 by omega)
  have hl : 0 < ((m-1:ℕ):ℝ) := by exact_mod_cast (show 0 < m-1 by omega)
  refine ⟨V,rfl,?_⟩
  change density χ M + θ ≤ (tail.card : ℝ) / ((m-1:ℕ):ℝ)
  apply (le_div_iff₀ hl).2
  rw [hm'] at bias
  nlinarith [density_nonneg χ M, mul_nonneg (sub_nonneg.mpr margin) hl.le]

end E138Regularity

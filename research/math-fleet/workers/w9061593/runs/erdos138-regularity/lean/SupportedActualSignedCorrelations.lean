import ActualOriginalSignalSignedSubscores

namespace E138Regularity.Higher
open Finset Complex Polynomial Classical E138Regularity.Straightening
open scoped BigOperators

/-- On an original host interval, a retained twice-twisted term has an actual
original source point in that interval. Consequently the signed correlation
bound can use those exact endpoints throughout its four physical cells. -/
theorem signed_subscores_on_original_host {p₀ p₁ p₂ : ℕ}
    [Fact p₀.Prime] [Fact p₁.Prime] (K₁ K₂ W : ℕ)
    (P₁ : Finset (Option (Fin 3)) → (ZMod p₀)[X]) (P₂ : Finset (Option (Fin 2)) → (ZMod p₁)[X])
    (f : ZMod p₀ → ℝ) (χ₁ : AddChar (ZMod p₀) ℂ) (χ₂ : AddChar (ZMod p₁) ℂ)
    (q₁ t₁ : ZMod p₀) (b₁ : Fin 3 → ZMod p₀) (v₁ : Fin 4 → Bool)
    (q₂ t₂ : ZMod p₁) (b₂ : Fin 2 → ZMod p₁) (v₂ : Fin 3 → Bool)
    (dr₁ : 8*K₁*q₁.val≤p₀) (dr₂ : 8*K₂*q₂.val≤p₁)
    (π₁ π₂ : ℂ → ℝ) (c₁ : π₁=Complex.re ∨ π₁=Complex.im) (c₂ : π₂=Complex.re ∨ π₂=Complex.im)
    (z : ℕ → ZMod p₂) (phase : ℕ → ℂ) (low high : ℤ)
    (supported : ∀ t : ZMod p₀, f t≠0 → low≤(t.val:ℤ) ∧ (t.val:ℤ)≤high) :
    let a₁ := originalPhysicalWindowStart t₁ b₁ v₁
    let a₂ := originalPhysicalWindowStart t₂ b₂ v₂
    let levels := [originalPositivePhysicalLevel K₂ a₂ q₂ dr₂,originalPositivePhysicalLevel K₁ a₁ q₁ dr₁]
    let g₁ (u : ZMod p₁) := π₁ (windowExtension K₁ (originalWindowSignal P₁ f χ₁ q₁ t₁ b₁ v₁) u)
    let w (j : ℕ) := (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (z j)):ℂ)*phase j
    ‖∑ j ∈ range W,w j‖≤∑ ns ∈ physicalLiftCandidates 2,
      ‖∑ j ∈ range W, if NormalizedPhysicalWord levels ((z j).val:ℤ) low high ns then w j else 0‖ := by
  classical
  intro a₁ a₂ levels g₁ w
  apply sum_norm_actual_supported_cells levels W (fun j => ((z j).val:ℤ)) low high w
  intro j _ outside
  let y := a₂+q₂*((z j).val:ZMod p₁)
  let old := a₁+q₁*(y.val:ZMod p₀)
  have inner : (originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ)=(y.val:ℤ) := by
    simpa only [Int.cast_natCast] using original_level_cyclic_value K₂ a₂ q₂ dr₂ ((z j).val:ℤ)
  have outer : (originalPositivePhysicalLevel K₁ a₁ q₁ dr₁).cyclic (y.val:ℤ)=(old.val:ℤ) := by
    simpa only [Int.cast_natCast] using original_level_cyclic_value K₁ a₁ q₁ dr₁ (y.val:ℤ)
  have zero : π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (z j))=0 := by
    rw [exact_two_stage_original_window K₁ K₂ P₁ P₂ f χ₁ χ₂ q₁ t₁ b₁ v₁ q₂ t₂ b₂ v₂ π₁ π₂ c₁ c₂]
    by_cases h₂ : (z j).val<K₂
    · rw [if_pos h₂]
      change (if y.val<K₁ then _ else 0)=0
      by_cases h₁ : y.val<K₁
      · rw [if_pos h₁]
        have oldZero : f old=0 := by
          by_contra nz
          obtain ⟨lo,hi⟩ := supported old nz
          apply outside
          change ((0≤((z j).val:ℤ) ∧ ((z j).val:ℤ)<(K₂:ℤ)) ∧
            (0≤(originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ) ∧
            (originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ)<(K₁:ℤ)) ∧ True) ∧
            low≤(originalPositivePhysicalLevel K₁ a₁ q₁ dr₁).cyclic
              ((originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ)) ∧
            (originalPositivePhysicalLevel K₁ a₁ q₁ dr₁).cyclic
              ((originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ))≤high
          rw [inner,outer]
          omega
        change (f old*π₁ (originalPhysicalWindowPhase P₁ χ₁ v₁ old))*π₂ (originalPhysicalWindowPhase P₂ χ₂ v₂ y)=0
        rw [oldZero,zero_mul,zero_mul]
      · exact if_neg h₁
    · exact if_neg h₂
  change (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (z j)):ℂ)*phase j=0
  rw [zero,Complex.ofReal_zero,zero_mul]

end E138Regularity.Higher

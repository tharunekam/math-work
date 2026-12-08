import SumOverActualNormalizedWordIntervals
import ActualWindowPhysicalLevel
import ExactOriginalTwoStageWindow

namespace E138Regularity.Higher
open Finset Complex Polynomial Classical E138Regularity.Straightening
open scoped BigOperators

/-- Splitting an original signal that vanishes on failed cuts preserves its
entire sum. Taking the triangle inequality after this step retains at least
its original absolute correlation across the signed subintervals. -/
theorem sum_norm_actual_supported_cells (levels : List PositivePhysicalLevel) (W : ℕ)
    (x : ℕ → ℤ) (low high : ℤ) (w : ℕ → ℂ)
    (vanish : ∀ j∈range W, ¬(PhysicalLevelsSupported levels (x j) ∧
      low≤originalFinalValue levels (x j) ∧ originalFinalValue levels (x j)≤high) → w j=0) :
    ‖∑ j ∈ range W,w j‖≤∑ ns ∈ physicalLiftCandidates levels.length,
      ‖∑ j ∈ range W, if NormalizedPhysicalWord levels (x j) low high ns then w j else 0‖ := by
  classical
  have exactSplit := sum_over_normalized_words levels W x low high w
  have same : (∑ j ∈ range W, if PhysicalLevelsSupported levels (x j) ∧
      low≤originalFinalValue levels (x j) ∧ originalFinalValue levels (x j)≤high then w j else 0)=
      ∑ j ∈ range W,w j := by
    apply sum_congr rfl
    intro j present
    split_ifs with h
    · rfl
    · exact (vanish j present h).symm
  rw [←same,←exactSplit]
  exact norm_sum_le _ _

/-- The actual terminal score on any sampled path, with the concrete real
or imaginary components and an arbitrary terminal complex phase, is
bounded by the four signed subsums. No hypothesis asks for cancellation
or smallness of the signal outside the two genuine windows. -/
theorem signed_subscores_of_original_two_stage_window {p₀ p₁ p₂ : ℕ}
    [Fact p₀.Prime] [Fact p₁.Prime] (K₁ K₂ W : ℕ)
    (P₁ : Finset (Option (Fin 3)) → (ZMod p₀)[X]) (P₂ : Finset (Option (Fin 2)) → (ZMod p₁)[X])
    (f : ZMod p₀ → ℝ) (χ₁ : AddChar (ZMod p₀) ℂ) (χ₂ : AddChar (ZMod p₁) ℂ)
    (q₁ t₁ : ZMod p₀) (b₁ : Fin 3 → ZMod p₀) (v₁ : Fin 4 → Bool)
    (q₂ t₂ : ZMod p₁) (b₂ : Fin 2 → ZMod p₁) (v₂ : Fin 3 → Bool)
    (dr₁ : 8*K₁*q₁.val≤p₀) (dr₂ : 8*K₂*q₂.val≤p₁)
    (π₁ π₂ : ℂ → ℝ) (c₁ : π₁=Complex.re ∨ π₁=Complex.im) (c₂ : π₂=Complex.re ∨ π₂=Complex.im)
    (z : ℕ → ZMod p₂) (phase : ℕ → ℂ) :
    let a₁ := originalPhysicalWindowStart t₁ b₁ v₁
    let a₂ := originalPhysicalWindowStart t₂ b₂ v₂
    let levels := [originalPositivePhysicalLevel K₂ a₂ q₂ dr₂,originalPositivePhysicalLevel K₁ a₁ q₁ dr₁]
    let g₁ (u : ZMod p₁) := π₁ (windowExtension K₁ (originalWindowSignal P₁ f χ₁ q₁ t₁ b₁ v₁) u)
    let w (j : ℕ) := (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (z j)):ℂ)*phase j
    ‖∑ j ∈ range W,w j‖≤∑ ns ∈ physicalLiftCandidates 2,
      ‖∑ j ∈ range W, if NormalizedPhysicalWord levels ((z j).val:ℤ) 0 ((p₀:ℤ)-1) ns then w j else 0‖ := by
  classical
  intro a₁ a₂ levels g₁ w
  apply sum_norm_actual_supported_cells levels W (fun j => ((z j).val:ℤ)) 0 ((p₀:ℤ)-1) w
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
      apply if_neg
      intro h₁
      apply outside
      change ((0≤((z j).val:ℤ) ∧ ((z j).val:ℤ)<(K₂:ℤ)) ∧
        (0≤(originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ) ∧
        (originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ)<(K₁:ℤ)) ∧ True) ∧
        0≤(originalPositivePhysicalLevel K₁ a₁ q₁ dr₁).cyclic
        ((originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ)) ∧
        (originalPositivePhysicalLevel K₁ a₁ q₁ dr₁).cyclic
        ((originalPositivePhysicalLevel K₂ a₂ q₂ dr₂).cyclic ((z j).val:ℤ))≤(p₀:ℤ)-1
      rw [inner,outer]
      have h := old.val_lt
      omega
    · exact if_neg h₂
  change (π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) (z j)):ℂ)*phase j=0
  rw [zero,Complex.ofReal_zero,zero_mul]

end E138Regularity.Higher

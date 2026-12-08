import OriginalPhysicalDilationFourier
import OriginalNonaffineRowSpectralPeak

open scoped BigOperators
open Finset Classical OMA.AP4Counting
namespace E138Regularity.PhysicalProbeSampling

private def reciprocalScalePerm {K : Type*} [Field K] (k : K) (hk : k≠0) : K ≃ K where
  toFun c := k/c
  invFun c := k/c
  left_inv c := by
    by_cases zero : c=0
    · simp [zero]
    · field_simp [zero,hk] <;> ring
  right_inv c := by
    by_cases zero : c=0
    · simp [zero]
    · field_simp [zero,hk] <;> ring

/-- At each fixed nonzero frequency the combined squared magnitude over ALL
nonzero row scales is δ(1−δ), independently of the chosen frequency. -/
theorem genuine_fixed_frequency_total_over_dilations {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (k : ZMod p) (hk : k≠0) :
    (∑ c∈(univ : Finset (ZMod p)).erase 0,
      originalSpectrum (fun t => OMA.AP4Counting.indicator S (c*t)) (AddChar.zmodAddEquiv k))
      = density S*(1-density S) := by
  classical
  let y := OMA.AP4Counting.indicator S
  let z := originalSpectrum y
  let χ : ZMod p ≃+ AddChar (ZMod p) ℂ := AddChar.zmodAddEquiv
  have total : (∑ t : ZMod p, z (χ t))=density S :=
    (Equiv.sum_comp χ.toEquiv z).trans (indicator_fourier_mass S)
  have perm : (∑ c : ZMod p, z (χ (k/c)))=density S :=
    (Equiv.sum_comp (reciprocalScalePerm k hk) (fun t => z (χ t))).trans total
  have zero : z (χ (k/0))=(density S)^2 := by
    rw [div_zero,map_zero]
    exact original_spectrum_zero _
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)),zero] at perm
  calc
    _ = ∑ c∈(univ : Finset (ZMod p)).erase 0, z (χ (k/c)) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact original_dilated_row_spectrum y c k (Finset.mem_erase.mp hc).1
    _ = _ := by nlinarith only [perm]

/-- The actual row scales at which the physical squared coefficient at k
is at least a prescribed threshold. -/
noncomputable def originalDetectedScales {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (k : ZMod p) (τ : ℝ) : Finset (ZMod p) := by
  classical exact ((univ : Finset (ZMod p)).erase 0).filter (fun c =>
    τ≤originalSpectrum (fun t => OMA.AP4Counting.indicator S (c*t)) (AddChar.zmodAddEquiv k))

theorem original_dictionary_detected_scale_bound {p : ℕ} [Fact p.Prime] (S K : Finset (ZMod p))
    (hK : 0∉K) (τ : ℝ) (hn : 0≤τ) :
    τ*((K.biUnion (fun k => originalDetectedScales S k τ)).card:ℝ) ≤
      (K.card:ℝ)*(density S*(1-density S)) := by
  classical
  let D k := originalDetectedScales S k τ
  have per (k : ZMod p) (hk : k∈K) : τ*((D k).card:ℝ) ≤ density S*(1-density S) := by
    let z (c : ZMod p) := originalSpectrum (fun t => OMA.AP4Counting.indicator S (c*t))
      (AddChar.zmodAddEquiv k)
    calc
      _ = ∑ _c∈D k, τ := by simp [mul_comm]
      _ ≤ ∑ c∈D k, z c := Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
      _ ≤ ∑ c∈(univ : Finset (ZMod p)).erase 0, z c := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => Complex.normSq_nonneg _)
      _ = _ := genuine_fixed_frequency_total_over_dilations S k (fun eq => hK (eq ▸ hk))
  have count : ((K.biUnion D).card:ℝ)≤∑ k∈K,((D k).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (K.biUnion D).card≤∑ k∈K,(D k).card)
  calc
    _ ≤ τ*∑ k∈K,((D k).card:ℝ) := mul_le_mul_of_nonneg_left count hn
    _ = ∑ k∈K,τ*((D k).card:ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ _k∈K,density S*(1-density S) := Finset.sum_le_sum per
    _ = _ := by simp

end E138Regularity.PhysicalProbeSampling

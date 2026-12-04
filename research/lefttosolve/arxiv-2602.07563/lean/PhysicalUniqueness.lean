import Mathlib

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundPhysicalUniqueness

variable {E : Type*} [Fintype E]

def costMap (s : Finset E) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ e ∈ s, v e
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum]

/-- Distinct physical edge sets tie only on a proper linear hyperplane. -/
theorem tieVolume (s t : Finset E) (hne : s ≠ t) :
    (volume : Measure (E → ℝ)) {v | ∑ e ∈ s, v e = ∑ e ∈ t, v e} = 0 := by
  classical
  let L := costMap s - costMap t
  have hk : L.ker ≠ ⊤ := by
    intro htop
    have heq (v : E → ℝ) : ∑ e ∈ s, v e = ∑ e ∈ t, v e := by
      have hv : v ∈ L.ker := by rw [htop]; exact Submodule.mem_top
      exact sub_eq_zero.mp hv
    apply hne
    ext e
    have hw := heq (fun j => if e=j then 1 else 0)
    by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp [hs, ht] at hw ⊢
  have hs : {v : E → ℝ | ∑ e ∈ s, v e = ∑ e ∈ t, v e} = (L.ker : Set (E → ℝ)) := by
    ext v
    change _ ↔ (∑ e ∈ s, v e) - (∑ e ∈ t, v e) = 0
    exact sub_eq_zero.symm
  rw [hs]
  exact Measure.addHaar_submodule volume L.ker hk

theorem allDistinct (μ : Measure (E → ℝ)) (hac : μ ≪ volume) :
    ∀ᵐ v ∂μ, ∀ s t : Finset E, (∑ e ∈ s, v e) = ∑ e ∈ t, v e → s=t := by
  classical
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro t
  by_cases h : s=t
  · exact Filter.Eventually.of_forall (fun _ _ => h)
  · have hz := hac (tieVolume s t h)
    have ha : ∀ᵐ v ∂μ, (∑ e ∈ s, v e) ≠ ∑ e ∈ t, v e := by
      rw [ae_iff]
      simpa using hz
    exact ha.mono fun _ ht he => (ht he).elim

/-- Any fixed nonempty finite family of physical edge sets has a unique
minimum almost surely under an absolutely continuous cost law. -/
theorem uniqueMin (μ : Measure (E → ℝ)) (hac : μ ≪ volume)
    (S : Finset (Finset E)) (hS : S.Nonempty) :
    ∀ᵐ v ∂μ, ∃! s : Finset E, s ∈ S ∧
      ∀ t ∈ S, (∑ e ∈ s, v e) ≤ ∑ e ∈ t, v e := by
  classical
  filter_upwards [allDistinct μ hac] with v hv
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (fun s => ∑ e ∈ s, v e) hS
  refine ⟨s, ⟨hs, hmin⟩, ?_⟩
  intro t ht
  exact hv t s (le_antisymm (ht.2 s hs) (hmin t ht.1))

end WastlundPhysicalUniqueness

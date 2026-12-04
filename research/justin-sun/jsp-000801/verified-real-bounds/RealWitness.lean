module

public import Witness
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace JSP801
open Finset

/-- The cast from integers to reals preserves all subset-sum equalities. -/
private theorem dissociated_of_real_image (s : Finset ℤ)
    (h : AddDissociated ((s.image ((↑) : ℤ → ℝ) : Finset ℝ) : Set ℝ)) :
    AddDissociated (s : Set ℤ) := by
  classical
  intro u hu v hv heq
  have ic : Function.Injective ((↑) : ℤ → ℝ) := Int.cast_injective
  have hu' : u ⊆ s := hu
  have hv' : v ⊆ s := hv
  apply Finset.image_injective ic
  apply h (show (↑(u.image ((↑) : ℤ → ℝ)) : Set ℝ) ⊆ s.image ((↑) : ℤ → ℝ) from Finset.image_mono ((↑) : ℤ → ℝ) hu')
    (show (↑(v.image ((↑) : ℤ → ℝ)) : Set ℝ) ⊆ s.image ((↑) : ℤ → ℝ) from Finset.image_mono ((↑) : ℤ → ℝ) hv')
  change ∑ x ∈ u.image ((↑) : ℤ → ℝ), x = ∑ x ∈ v.image ((↑) : ℤ → ℝ), x
  simp only [Finset.sum_image (fun _ _ _ _ h' ↦ ic h')]
  change ∑ x ∈ u, x = ∑ x ∈ v, x at heq
  simpa only [Int.cast_sum] using congrArg ((↑) : ℤ → ℝ) heq

/-- Every dissociated real subset of the cast integer witness respects the checked bound. -/
theorem real_card_bound_of_check (xs : List ℕ) (A : Finset ℤ) (d : ℕ)
    (hm : ∀ x ∈ A, x.natAbs ∈ xs) (hc : excludes xs (d+1) 1 = true)
    (B : Finset ℝ) (hB : B ⊆ A.image ((↑) : ℤ → ℝ)) (hd : AddDissociated (B : Set ℝ)) :
    B.card ≤ d := by
  classical
  have ic : Function.Injective ((↑) : ℤ → ℝ) := Int.cast_injective
  obtain ⟨s,hs,rfl⟩ := Finset.subset_image_iff.mp hB
  rw [Finset.card_image_of_injective _ ic]
  exact Nat.lt_succ_iff.mp (excludes_correct xs (d+1) hc s (fun x hx ↦ hm x (hs hx))
    (dissociated_of_real_image s hd))

/-- Expand the natural magnitudes to the actual signed integer counterexample candidate. -/
def signedSet (xs : List ℕ) : Finset ℤ :=
  xs.toFinset.biUnion fun x ↦ {(x : ℤ), -(x : ℤ)}

lemma mem_magnitudes {xs : List ℕ} {x : ℤ} (hx : x ∈ signedSet xs) : x.natAbs ∈ xs := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_insert.mp hx with eq | h
  · simpa [eq] using ha
  · have eq : x = -(a : ℤ) := Finset.mem_singleton.mp h
    simpa [eq] using ha

#print axioms real_card_bound_of_check
end JSP801

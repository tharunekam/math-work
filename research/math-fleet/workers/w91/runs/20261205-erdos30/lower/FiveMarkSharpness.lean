import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Tactic

/-! At five marks the endpoint (q-1)^2-4 is optimal. -/

namespace W91.FiveMarkSharpness

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def pairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun z => z.2 < z.1

private def differences (A : Finset ℕ) : Finset ℕ :=
  (pairs A).image fun z => z.1-z.2

private theorem differences_card {A : Finset ℕ} (h : IsSidon (A : Set ℕ)) :
    (differences A).card = (pairs A).card := by
  unfold differences
  apply Finset.card_image_of_injOn
  intro u hu v hv huv
  obtain ⟨huA,hult⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvA,hvlt⟩ := Finset.mem_filter.mp hv
  obtain ⟨hu₁,hu₂⟩ := Finset.mem_product.mp huA
  obtain ⟨hv₁,hv₂⟩ := Finset.mem_product.mp hvA
  obtain ⟨h₁,h₂⟩ := Finset.IsSidon.eq_of_tsub h hu₁ hu₂ hv₁ hv₂ hult hvlt huv
  exact Prod.ext h₁ h₂

/-- Each of the 462 five-element subsets repeats a positive difference. -/
private theorem five_mark_collision :
    ∀ A ∈ (Finset.Icc 1 11 : Finset ℕ).powersetCard 5,
      (differences A).card < (pairs A).card := by decide

theorem h_eleven_eq_four :
    (Finset.Icc 1 11 : Finset ℕ).maxSidonSubsetCard = 4 := by
  apply le_antisymm
  · unfold Finset.maxSidonSubsetCard
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub,hS⟩ := Finset.mem_filter.mp hA
    by_contra! hgt
    have hsize : 5 ≤ A.card := by omega
    obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq hsize
    have hmem : B ∈ (Finset.Icc 1 11 : Finset ℕ).powersetCard 5 :=
      Finset.mem_powersetCard.mpr ⟨hBA.trans (Finset.mem_powerset.mp hsub),hB⟩
    have hBsid : IsSidon (B : Set ℕ) := Set.IsSidon.subset hS (fun _ he => hBA he)
    exact (ne_of_lt (five_mark_collision B hmem)) (differences_card hBsid)
  · let A : Finset ℕ := {1,2,4,8}
    have hsub : A ⊆ Finset.Icc 1 11 := by decide
    have hS : IsSidon (A : Set ℕ) := by decide
    have hcard : A.card = 4 := by decide
    rw [← hcard]
    unfold Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hS⟩)

theorem no_uniform_five_site_gain :
    ¬ ∀ q : ℕ, q.Prime → 5 ≤ q →
      q ≤ (Finset.Icc 1 ((q-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by
  intro h
  have hf : 5 ≤ (Finset.Icc 1 11 : Finset ℕ).maxSidonSubsetCard :=
    h 5 (by decide) (by decide)
  rw [h_eleven_eq_four] at hf
  omega

end W91.FiveMarkSharpness

/- SPDX-License-Identifier: Apache-2.0
A concrete four-block sufficient interface for the expanded-CNF class.
No negative Ramsey statement is assumed inside the ordinal decomposition.
-/
import W19ThreeSummands
namespace W19FourSummands
open Ordinal Cardinal W19OrdinalFrontier W19ThreeSummands
universe u

private theorem split_list (xs : List Ordinal.{u}) (hs : xs.Pairwise (· ≥ ·)) (hl : 4 ≤ xs.length) :
    ∃ p a b c : Ordinal.{u}, b ≤ a ∧ c ≤ b ∧ ω ^ a ≤ p ∧
      (xs.map (fun e => (ω : Ordinal.{u}) ^ e)).sum = p + ω ^ a + ω ^ b + ω ^ c := by
  induction xs with
  | nil => simp at hl
  | cons d xs ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hs
    by_cases hh : 4 ≤ xs.length
    · obtain ⟨p,a,b,c,hba,hcb,ha,he⟩ := ih ht hh
      refine ⟨ω^d+p,a,b,c,hba,hcb,ha.trans le_add_self,?_⟩
      simp [he,add_assoc]
    · have hl₃ : xs.length=3 := by simp only [List.length_cons] at hl; omega
      obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl₃
      have hda : a≤d := hd _ (by simp)
      have hba : b≤a := (List.pairwise_cons.mp ht).1 _ (by simp)
      have hcb : c≤b := (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).1 _ (by simp)
      exact ⟨ω^d,a,b,c,hba,hcb,(Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr hda,
        by simp [add_assoc]⟩

theorem split (γ : Ordinal.{u}) (hc : 4 ≤ indecCount γ) :
    ∃ p a b c : Ordinal.{u}, b ≤ a ∧ c ≤ b ∧ ω^a ≤ p ∧ γ = p+ω^a+ω^b+ω^c := by
  have len : 4 ≤ (expandedExponents γ).length := by simpa only [expandedExponents_length] using hc
  simpa only [expandedExponents_sum] using split_list _ (expandedExponents_sorted γ) len

theorem countable_split (γ : Ordinal.{u}) (hγ : γ.card ≤ ℵ₀) (hc : 4 ≤ indecCount γ) :
    ∃ p a b c : Ordinal.{u}, p.card ≤ ℵ₀ ∧ a.card ≤ ℵ₀ ∧ b.card ≤ ℵ₀ ∧ c.card ≤ ℵ₀ ∧
      b ≤ a ∧ c ≤ b ∧ ω^a ≤ p ∧ γ = p+ω^a+ω^b+ω^c := by
  obtain ⟨p,a,b,c,hba,hcb,hap,he⟩ := split γ hc
  have hle : p ≤ γ := he ▸ le_trans (le_trans le_self_add le_self_add) le_self_add
  have hpc := (Ordinal.card_le_card hle).trans hγ
  have hac := (countable_omega_power_iff a).mp ((Ordinal.card_le_card hap).trans hpc)
  have hbc := (Ordinal.card_le_card hba).trans hac
  exact ⟨p,a,b,c,hpc,hac,hbc,(Ordinal.card_le_card hcb).trans hbc,hba,hcb,hap,he⟩

theorem classE_of_four_blocks
    (H : ∀ p a b c : Ordinal.{u}, p.card ≤ ℵ₀ → a.card ≤ ℵ₀ → b.card ≤ ℵ₀ → c.card ≤ ℵ₀ →
      b ≤ a → c ≤ b → ω^a ≤ p → ¬ Ramsey (ω ^ (p+ω^a+ω^b+ω^c)))
    (β : Ordinal.{u}) (hb : β.card ≤ ℵ₀) (hE : ClassE β) : ¬ Ramsey β := by
  obtain ⟨_,γ,rfl,hc⟩ := hE
  obtain ⟨p,a,b,c,hp,ha,hb',hc',hba,hcb,hap,he⟩ :=
    countable_split γ ((countable_omega_power_iff γ).mp hb) hc
  rw [he]
  exact H p a b c hp ha hb' hc' hba hcb hap
end W19FourSummands

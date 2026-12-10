import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1
import Mathlib.Data.Finset.Card

/-!
Split the interval at 45 and record the smaller and larger half populations.
If both halves contain at most 20 points, the required bound is immediate.
The three remaining cases ask for the opposite-half bounds at densities
21 and 22 and the full bound when a half contains at least 23 points.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    max a b = 21 → min a b ≤ 19

def H2 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    max a b = 22 → min a b ≤ 18

def H3 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    23 ≤ max a b → T.card ≤ 40

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1 := by
  intro at21 at22 large T inside free
  let a := (T.filter (fun i => i ≤ 45)).card
  let b := (T.filter (fun i => ¬ i ≤ 45)).card
  have total : a+b = T.card := T.card_filter_add_card_filter_not (fun i => i ≤ 45)
  have order : min a b ≤ max a b := le_trans (min_le_left _ _) (le_max_left _ _)
  have sizes : min a b + max a b = T.card := by
    rcases le_total a b with ab | ba
    · simpa only [min_eq_left ab,max_eq_right ab] using total
    · simpa only [min_eq_right ba,max_eq_left ba,Nat.add_comm b a] using total
  have first : max a b = 21 → min a b ≤ 19 := at21 T inside free
  have second : max a b = 22 → min a b ≤ 18 := at22 T inside free
  by_cases dense : 23 ≤ max a b
  · exact large T inside free dense
  · omega

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

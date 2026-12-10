import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib.Data.Finset.Card

/-!
An upper bound of 24 in either half leaves two dense cases. At 23 points
the opposite half must contain at most 17, and at 24 it must contain at most 16.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    max a b ≤ 24

def H2 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    max a b = 23 → min a b ≤ 17

def H3 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    let a := (T.filter (fun i => i ≤ 45)).card
    let b := (T.filter (fun i => ¬ i ≤ 45)).card
    max a b = 24 → min a b ≤ 16

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1.H3 := by
  intro cap at23 at24 T inside free
  let a := (T.filter (fun i => i ≤ 45)).card
  let b := (T.filter (fun i => ¬ i ≤ 45)).card
  have total : a+b = T.card := T.card_filter_add_card_filter_not (fun i => i ≤ 45)
  have sizes : min a b + max a b = T.card := by
    rcases le_total a b with ab | ba
    · simpa only [min_eq_left ab,max_eq_right ab] using total
    · simpa only [min_eq_right ba,max_eq_left ba,Nat.add_comm b a] using total
  change 23 ≤ max a b → T.card ≤ 40
  intro dense
  have bound : max a b ≤ 24 := cap T inside free
  have first : max a b = 23 → min a b ≤ 17 := at23 T inside free
  have second : max a b = 24 → min a b ≤ 16 := at24 T inside free
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1

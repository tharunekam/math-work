import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! Explicit finite witnesses for the prime-71 child of the finite-43 reduction.
TheBarLab supplied the registered recurrence. W43, W36 and W114 developed
the original arithmetic. The local prices here certify the displayed family. -/

open Finset
namespace MathFleet.W406.Outer71SmallestFamily

private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  letI : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 45 ∧ b = 71 ∧ c = 0 ∧ D = 134217728 ∧ X = {13,19,31,43,71}) ∨
  (l = 44 ∧ b = 103 ∧ c = 0 ∧ D = 1073741824 ∧ X = {19,31,43,71,103}) ∨
  (l = 43 ∧ b = 127 ∧ c = 0 ∧ D = 137438953472 ∧ X = {19,31,43,71,103,127}) ∨
  (l = 44 ∧ b = 127 ∧ c = 0 ∧ D = 17179869184 ∧ X = {13,19,31,43,71,127})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 291, 13,
        (fun f => ((if f = 19 then 55 else if f = 71 then 30 else 29) : ℚ) / 4096), (29/4096 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 493, 13,
        (fun f => ((if f = 19 then 55 else if f = 71 then 30 else 17) : ℚ) / 4096), (17/4096 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128, 4339, 13,
        (fun f => ((if f = 19 then 874 else if f = 31 then 133 else if f = 71 then 465 else if f = 103 then 160 else 31) : ℚ) / 65536), (31/65536 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 578, 13,
        (fun f => ((if f = 19 then 110 else if f = 71 then 59 else 29) : ℚ) / 8192), (29/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega

end MathFleet.W406.Outer71SmallestFamily

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  MathFleet.W406.Outer71SmallestFamily.witness

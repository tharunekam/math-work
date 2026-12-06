import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! The level-45 witness for the prime-71 branch of Erdős 1052.
TheBarLab formulated the parent witness rule. W43 and W36 developed the
original search, and W114 recorded its rational certificates. Each case
below gives the original row and proves that the finite family is closed. -/

open Finset

namespace MathFleet.W406.Finite71

private theorem fromFinset {α : Type} (s : Finset α) (P : α → Prop)
    (h : ∀ x : s, P x) : ∀ x ∈ s, P x := fun x hx => h ⟨x,hx⟩

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 45 ∧ b = 71 ∧ c = 0 ∧ D = 134217728 ∧ X = {13,19,31,43,71}) ∨
  (l = 44 ∧ b = 103 ∧ c = 0 ∧ D = 1073741824 ∧ X = {19,31,43,71,103}) ∨
  (l = 43 ∧ b = 127 ∧ c = 0 ∧ D = 137438953472 ∧ X = {19,31,43,71,103,127}) ∨
  (l = 42 ∧ b = 151 ∧ c = 0 ∧ D = 1099511627776 ∧ X = {31,43,71,103,127,151}) ∨
  (l = 44 ∧ b = 127 ∧ c = 0 ∧ D = 17179869184 ∧ X = {13,19,31,43,71,127})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 512, 13,
        (fun f => ((if f = 19 then 223697 else if f = 71 then 118988 else 65665) : ℚ) / 16777216),
        (65665 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 512, 13,
        (fun f => ((if f = 19 then 223697 else if f = 71 then 118988 else 65665) : ℚ) / 16777216),
        (65665 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 608, 13,
        (fun f => ((if f = 19 then 55371 else if f = 71 then 118988 else 55280) : ℚ) / 16777216),
        (55280 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel
    · obtain rfl : l = 41 := by omega
      refine Or.inr ⟨152, 1216, 13,
        (fun f => ((if f = 31 then 33894 else if f = 71 then 118988 else if f = 103 then 40821 else 27617) : ℚ) / 16777216),
        (27617 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 1024, 13,
        (fun f => ((if f = 19 then 223697 else if f = 31 then 33894 else if f = 71 then 118988 else 32801) : ℚ) / 16777216),
        (32801 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel

end MathFleet.W406.Finite71

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  MathFleet.W406.Finite71.witness

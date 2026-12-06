import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! The exact level-44 prime-127 witness below the prime-47 branch.
TheBarLab formulated the registered witness rule, W43 and W36 developed
the search, and W114 supplied the rational prices and successor lists. -/

open Finset

namespace MathFleet.W406.Finite47Child127

private theorem fromFinset {α : Type} (s : Finset α) (P : α → Prop)
    (h : ∀ x : s, P x) : ∀ x ∈ s, P x := fun x hx => h ⟨x,hx⟩

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 44 ∧ b = 127 ∧ c = 1 ∧ D = 34359738368 ∧ X = {13,19,31,43,47,127}) ∨
  (l = 43 ∧ b = 151 ∧ c = 1 ∧ D = 274877906944 ∧ X = {13,31,43,47,127,151})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨152, 35667, 13,
        (fun f => ((if f = 19 then 1771852 else if f = 31 then 1084588 else if f = 43 then 481068 else if f = 47 then 1431656 else if f = 127 then 30106 else 646055) : ℚ) / 536870912),
        (5651273 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 45965, 13,
        (fun f => ((if f = 31 then 1084588 else if f = 43 then 481068 else if f = 47 then 1431656 else if f = 127 then 23361 else if f = 151 then 222307 else 646055) : ℚ) / 536870912),
        (5651273 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel

end MathFleet.W406.Finite47Child127

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  MathFleet.W406.Finite47Child127.witness

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! The exact level-44 prime-113 witness below the prime-47 branch.
TheBarLab formulated the registered witness rule, W43 and W36 developed
the search, and W114 supplied the rational prices and successor lists. -/

open Finset

namespace MathFleet.W406.Finite47Child113

private theorem fromFinset {α : Type} (s : Finset α) (P : α → Prop)
    (h : ∀ x : s, P x) : ∀ x ∈ s, P x := fun x hx => h ⟨x,hx⟩

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 44 ∧ b = 113 ∧ c = 0 ∧ D = 536870912 ∧ X = {13,31,43,47,113})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨114, 27656, 7,
        (fun f => ((if f = 31 then 1084588 else if f = 43 then 195155 else if f = 47 then 1431656 else if f = 113 then 38827 else 766980) : ℚ) / 536870912),
        (38827 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j
      apply fromFinset
      revert k j
      decide +kernel

end MathFleet.W406.Finite47Child113

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 :=
  MathFleet.W406.Finite47Child113.witness

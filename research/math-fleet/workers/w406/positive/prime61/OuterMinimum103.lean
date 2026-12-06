import MathFleet.W406.OuterSupportBounds

/-! The attained three-state prime-103 cardinality for TheBarLab's registered finite witness. -/
open Finset
namespace MathFleet.W406.MinimumOuterArms
open MathFleet.W114
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private def support103 : Support :=
  {(45, ⟨103,2,134217728,{19,31,43,103}⟩),
  (44, ⟨113,1,268435456,{31,43,103,113}⟩),
  (44, ⟨127,2,17179869184,{19,31,43,103,127}⟩)}

private noncomputable def row103_0 :
    PLift (Row (active support103 44) 103 2 134217728 {19,31,43,103}) := ⟨by
  refine Or.inr ⟨128, 513, 13,
    (fun f => ((if f = 19 then 14 else 4) : ℚ) / 1024), (11/1024 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

private noncomputable def row103_1 :
    PLift (Row (active support103 43) 113 1 268435456 {31,43,103,113}) := ⟨by
  refine Or.inr ⟨114, 1616, 7,
    (fun f => ((if f = 31 then 67 else if f = 103 then 80 else 41) : ℚ) / 32768), (345/32768 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

private noncomputable def row103_2 :
    PLift (Row (active support103 43) 127 2 17179869184 {19,31,43,103,127}) := ⟨by
  refine Or.inr ⟨128, 11616, 13,
    (fun f => ((if f = 31 then 1060 else if f = 43 then 191 else if f = 103 then 1276 else if f = 127 then 91 else 6991) : ℚ) / 524288), (5519/524288 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

private theorem attains103 : Realizes support103 (45, ⟨103,2,134217728,{19,31,43,103}⟩) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro st h
    simp [support103] at h
  · intro l b c D X h
    simp only [active, support103, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, State.mk.injEq] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      exact row103_0.down
    · obtain rfl : l = 43 := by omega
      exact row103_1.down
    · obtain rfl : l = 43 := by omega
      exact row103_2.down

theorem minimum103 :
    (∃ s : Support, Realizes s (45, ⟨103,2,134217728,{19,31,43,103}⟩) ∧ s.card = 3) ∧
    ∀ s : Support, Realizes s (45, ⟨103,2,134217728,{19,31,43,103}⟩) → 3 ≤ s.card := by
  refine ⟨⟨support103,attains103,by decide +kernel⟩, ?_⟩
  rintro s ⟨state103,_,next⟩
  obtain ⟨c113,c127⟩ := necessary103 (next 44 103 2 134217728 {19,31,43,103} state103)
  have subset : support103 ⊆ s := by
    intro t ht
    simp only [support103, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  simpa only [show support103.card = 3 by decide +kernel] using Finset.card_le_card subset

end MathFleet.W406.MinimumOuterArms

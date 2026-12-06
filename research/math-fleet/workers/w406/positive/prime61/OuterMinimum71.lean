import MathFleet.W406.OuterSupportBounds

/-! The attained four-state prime-71 cardinality for TheBarLab's registered finite witness. -/
open Finset
namespace MathFleet.W406.MinimumOuterArms
open MathFleet.W114
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private def support71 : Support :=
  {(45, ⟨71,0,134217728,{13,19,31,43,71}⟩),
  (44, ⟨103,0,1073741824,{19,31,43,71,103}⟩),
  (43, ⟨127,0,137438953472,{19,31,43,71,103,127}⟩),
  (44, ⟨127,0,17179869184,{13,19,31,43,71,127}⟩)}

private noncomputable def row71_0 :
    PLift (Row (active support71 44) 71 0 134217728 {13,19,31,43,71}) := ⟨by
  refine Or.inr ⟨128, 291, 13,
    (fun f => ((if f = 19 then 55 else if f = 71 then 30 else 29) : ℚ) / 4096), (29/4096 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

private noncomputable def row71_1 :
    PLift (Row (active support71 43) 103 0 1073741824 {19,31,43,71,103}) := ⟨by
  refine Or.inr ⟨128, 493, 13,
    (fun f => ((if f = 19 then 55 else if f = 71 then 30 else 17) : ℚ) / 4096), (17/4096 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

private noncomputable def row71_2 :
    PLift (Row (active support71 42) 127 0 137438953472 {19,31,43,71,103,127}) := ⟨by
  refine Or.inr ⟨128, 4339, 13,
    (fun f => ((if f = 19 then 874 else if f = 31 then 133 else if f = 71 then 465 else if f = 103 then 160 else 31) : ℚ) / 65536), (31/65536 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

private noncomputable def row71_3 :
    PLift (Row (active support71 43) 127 0 17179869184 {13,19,31,43,71,127}) := ⟨by
  refine Or.inr ⟨128, 578, 13,
    (fun f => ((if f = 19 then 110 else if f = 71 then 59 else 29) : ℚ) / 8192), (29/8192 : ℚ),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

private theorem attains71 : Realizes support71 (45, ⟨71,0,134217728,{13,19,31,43,71}⟩) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro st h
    simp [support71] at h
  · intro l b c D X h
    simp only [active, support71, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, State.mk.injEq] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      exact row71_0.down
    · obtain rfl : l = 43 := by omega
      exact row71_1.down
    · obtain rfl : l = 42 := by omega
      exact row71_2.down
    · obtain rfl : l = 43 := by omega
      exact row71_3.down

theorem minimum71 :
    (∃ s : Support, Realizes s (45, ⟨71,0,134217728,{13,19,31,43,71}⟩) ∧ s.card = 4) ∧
    ∀ s : Support, Realizes s (45, ⟨71,0,134217728,{13,19,31,43,71}⟩) → 4 ≤ s.card := by
  refine ⟨⟨support71,attains71,by decide +kernel⟩, ?_⟩
  rintro s ⟨state71,_,next⟩
  obtain ⟨c103,c127⟩ := necessary71 (next 44 71 0 134217728 {13,19,31,43,71} state71)
  have d127 := necessaryInner103 (next 43 103 0 1073741824 {19,31,43,71,103} c103)
  have subset : support71 ⊆ s := by
    intro t ht
    simp only [support71, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  simpa only [show support71.card = 4 by decide +kernel] using Finset.card_le_card subset

end MathFleet.W406.MinimumOuterArms

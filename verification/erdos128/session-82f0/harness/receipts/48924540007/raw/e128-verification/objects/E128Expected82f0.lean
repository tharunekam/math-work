import E128Session82f0.Compact.FastResidualProbe

/- Independent literal check of compressed q leaf 3 only. All seven branch
hypotheses remain explicit; no full-domain or original-donor binding is asserted. -/
namespace E128Expected82f0

def literalMass (w : Fin 13 → ℝ) : ℝ :=
  w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12

/-- Ordered energy: twice the sum over the 28 literal undirected edges. -/
def literalEnergy (w : Fin 13 → ℝ) : ℝ :=
  2 * (w 0 * w 3 + w 0 * w 4 + w 0 * w 5 + w 0 * w 7 + w 0 * w 10 + w 1 * w 4 + w 1 * w 5 + w 1 * w 6 + w 1 * w 7 + w 1 * w 10 + w 2 * w 5 + w 2 * w 6 + w 2 * w 8 + w 2 * w 11 + w 3 * w 6 + w 3 * w 8 + w 3 * w 11 + w 4 * w 8 + w 4 * w 11 + w 5 * w 9 + w 6 * w 9 + w 7 * w 8 + w 7 * w 12 + w 8 * w 9 + w 9 * w 10 + w 9 * w 12 + w 10 * w 11 + w 11 * w 12)

private theorem mass_eq (w : Fin 13 → ℝ) : E128Session82f0.QPrototype.mass w = literalMass w := by
  unfold E128Session82f0.QPrototype.mass literalMass
  ring

private theorem energy_eq (w : Fin 13 → ℝ) : E128Session82f0.QPrototype.energy w = literalEnergy w := by
  unfold E128Session82f0.QPrototype.energy literalEnergy
  ring

set_option maxHeartbeats 2000000 in
theorem exact_type (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hI00 : (w 0 + w 1 + w 2 + w 9) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI01 : (w 1 + w 2 + w 3 + w 9) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI02 : (w 2 + w 3 + w 4 + w 7 + w 9) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI03 : (w 2 + w 3 + w 4 + w 7 + w 10) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI04 : (w 3 + w 4 + w 5 + w 7 + w 10) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI05 : (w 4 + w 5 + w 6 + w 7 + w 10) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI06 : (w 5 + w 6 + w 7 + w 11) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI07 : (w 0 + w 1 + w 8 + w 11) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI08 : (w 0 + w 6 + w 8 + w 11) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI09 : (w 5 + w 6 + w 8 + w 11) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI10 : (w 0 + w 1 + w 9 + w 11) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI11 : (w 7 + w 9 + w 11) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI12 : (w 0 + w 1 + w 2 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI13 : (w 1 + w 2 + w 3 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI14 : (w 0 + w 1 + w 8 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI15 : (w 0 + w 6 + w 8 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI16 : (w 2 + w 3 + w 4 + w 10 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI17 : (w 3 + w 4 + w 5 + w 10 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI18 : (w 4 + w 5 + w 6 + w 10 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hI19 : (w 5 + w 6 + w 8 + w 10 + w 12) ≤ (3 / 8 : ℝ) * literalMass w)
    (hHeavy : (1 / 2 : ℝ) * literalMass w ≤ (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 8))
    (hPath0 : (1 / 2 : ℝ) * literalMass w ≤ (w 2 + w 3 + w 4 + w 5 + w 7 + w 9 + w 10))
    (hPath1 : (1 / 2 : ℝ) * literalMass w ≤ (w 0 + w 1 + w 2 + w 3 + w 4 + w 10 + w 12))
    (hPath2 : (-1 / 2 : ℝ) * literalMass w ≤ ((-w 0) + (-w 1) + (-w 2) + (-w 3) + (-w 12)))
    (hPath3 : (1 / 2 : ℝ) * literalMass w ≤ (w 0 + w 1 + w 2 + w 3 + w 9 + w 12))
    (hPath4 : (-1 / 2 : ℝ) * literalMass w ≤ ((-w 3) + (-w 4) + (-w 5) + (-w 6) + (-w 10) + (-w 12)))
    (hPath5 : (-1 / 2 : ℝ) * literalMass w ≤ ((-w 2) + (-w 3) + (-w 4) + (-w 5) + (-w 10) + (-w 12)))
    (hPath6 : (1 / 2 : ℝ) * literalMass w ≤ (w 2 + w 3 + w 4 + w 5 + w 7 + w 10 + w 12))
    : ∃ t : Fin 13 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        literalMass t = literalMass w / 2 ∧
        literalEnergy t ≤ (literalMass w)^2 / 25 := by
  have hf0 : 0 ≤ E128Session82f0.QPrototype.f0 w := by
    dsimp [E128Session82f0.QPrototype.f0, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI00
    linarith only [hI00]
  have hf1 : 0 ≤ E128Session82f0.QPrototype.f1 w := by
    dsimp [E128Session82f0.QPrototype.f1, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI01
    linarith only [hI01]
  have hf2 : 0 ≤ E128Session82f0.QPrototype.f2 w := by
    dsimp [E128Session82f0.QPrototype.f2, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI02
    linarith only [hI02]
  have hf3 : 0 ≤ E128Session82f0.QPrototype.f3 w := by
    dsimp [E128Session82f0.QPrototype.f3, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI03
    linarith only [hI03]
  have hf4 : 0 ≤ E128Session82f0.QPrototype.f4 w := by
    dsimp [E128Session82f0.QPrototype.f4, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI04
    linarith only [hI04]
  have hf5 : 0 ≤ E128Session82f0.QPrototype.f5 w := by
    dsimp [E128Session82f0.QPrototype.f5, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI05
    linarith only [hI05]
  have hf6 : 0 ≤ E128Session82f0.QPrototype.f6 w := by
    dsimp [E128Session82f0.QPrototype.f6, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI06
    linarith only [hI06]
  have hf7 : 0 ≤ E128Session82f0.QPrototype.f7 w := by
    dsimp [E128Session82f0.QPrototype.f7, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI07
    linarith only [hI07]
  have hf8 : 0 ≤ E128Session82f0.QPrototype.f8 w := by
    dsimp [E128Session82f0.QPrototype.f8, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI08
    linarith only [hI08]
  have hf9 : 0 ≤ E128Session82f0.QPrototype.f9 w := by
    dsimp [E128Session82f0.QPrototype.f9, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI09
    linarith only [hI09]
  have hf10 : 0 ≤ E128Session82f0.QPrototype.f10 w := by
    dsimp [E128Session82f0.QPrototype.f10, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI10
    linarith only [hI10]
  have hf11 : 0 ≤ E128Session82f0.QPrototype.f11 w := by
    dsimp [E128Session82f0.QPrototype.f11, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI11
    linarith only [hI11]
  have hf12 : 0 ≤ E128Session82f0.QPrototype.f12 w := by
    dsimp [E128Session82f0.QPrototype.f12, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI12
    linarith only [hI12]
  have hf13 : 0 ≤ E128Session82f0.QPrototype.f13 w := by
    dsimp [E128Session82f0.QPrototype.f13, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI13
    linarith only [hI13]
  have hf14 : 0 ≤ E128Session82f0.QPrototype.f14 w := by
    dsimp [E128Session82f0.QPrototype.f14, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI14
    linarith only [hI14]
  have hf15 : 0 ≤ E128Session82f0.QPrototype.f15 w := by
    dsimp [E128Session82f0.QPrototype.f15, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI15
    linarith only [hI15]
  have hf16 : 0 ≤ E128Session82f0.QPrototype.f16 w := by
    dsimp [E128Session82f0.QPrototype.f16, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI16
    linarith only [hI16]
  have hf17 : 0 ≤ E128Session82f0.QPrototype.f17 w := by
    dsimp [E128Session82f0.QPrototype.f17, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI17
    linarith only [hI17]
  have hf18 : 0 ≤ E128Session82f0.QPrototype.f18 w := by
    dsimp [E128Session82f0.QPrototype.f18, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI18
    linarith only [hI18]
  have hf19 : 0 ≤ E128Session82f0.QPrototype.f19 w := by
    dsimp [E128Session82f0.QPrototype.f19, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hI19
    linarith only [hI19]
  have hf20 : 0 ≤ E128Session82f0.QPrototype.f20 w := by
    dsimp [E128Session82f0.QPrototype.f20, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hHeavy
    linarith only [hHeavy]
  have hp0 : 0 ≤ E128Session82f0.QPrototype.path0 w := by
    dsimp [E128Session82f0.QPrototype.path0, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath0
    linarith only [hPath0]
  have hp1 : 0 ≤ E128Session82f0.QPrototype.path1 w := by
    dsimp [E128Session82f0.QPrototype.path1, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath1
    linarith only [hPath1]
  have hp2 : 0 ≤ E128Session82f0.QPrototype.path2 w := by
    dsimp [E128Session82f0.QPrototype.path2, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath2
    linarith only [hPath2]
  have hp3 : 0 ≤ E128Session82f0.QPrototype.path3 w := by
    dsimp [E128Session82f0.QPrototype.path3, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath3
    linarith only [hPath3]
  have hp4 : 0 ≤ E128Session82f0.QPrototype.path4 w := by
    dsimp [E128Session82f0.QPrototype.path4, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath4
    linarith only [hPath4]
  have hp5 : 0 ≤ E128Session82f0.QPrototype.path5 w := by
    dsimp [E128Session82f0.QPrototype.path5, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath5
    linarith only [hPath5]
  have hp6 : 0 ≤ E128Session82f0.QPrototype.path6 w := by
    dsimp [E128Session82f0.QPrototype.path6, E128Session82f0.QPrototype.mass]
    dsimp [literalMass] at hPath6
    linarith only [hPath6]
  obtain ⟨t, ht, hm, he⟩ := E128Session82f0.Compact.FastResidual.leaf3 w hw hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [mass_eq] using hm
  · simpa only [mass_eq, energy_eq] using he

end E128Expected82f0

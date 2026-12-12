import E128Session82f0.Compact.FastResidualTiny
import E128Session82f0.Compact.Leaf3

/- Structural-list timing prototype on the exact accepted conditional leaf3.
The existing algebraic bridge lemmas are reused; the old leaf3 proof and old
leaf3_checked proof are not invoked. No full-donor assertion is made.
All sources are still uncompiled pending the dedicated strict hosted gate. -/
set_option autoImplicit false

namespace E128Session82f0.Compact.FastResidual

/-- Only the new Boolean computation is evaluated here. -/
theorem fastLeaf3_computed : checkLeafFast leaf3System leaf3Graph leaf3Data = true := by
  decide +kernel

theorem fastLeaf3_checked : CheckLeaf leaf3System leaf3Graph leaf3Data :=
  checkLeafFast_sound leaf3System leaf3Graph leaf3Data fastLeaf3_computed

theorem leaf3 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ E128Session82f0.QPrototype.f0 w)
    (h14 : 0 ≤ E128Session82f0.QPrototype.f1 w)
    (h15 : 0 ≤ E128Session82f0.QPrototype.f2 w)
    (h16 : 0 ≤ E128Session82f0.QPrototype.f3 w)
    (h17 : 0 ≤ E128Session82f0.QPrototype.f4 w)
    (h18 : 0 ≤ E128Session82f0.QPrototype.f5 w)
    (h19 : 0 ≤ E128Session82f0.QPrototype.f6 w)
    (h20 : 0 ≤ E128Session82f0.QPrototype.f7 w)
    (h21 : 0 ≤ E128Session82f0.QPrototype.f8 w)
    (h22 : 0 ≤ E128Session82f0.QPrototype.f9 w)
    (h23 : 0 ≤ E128Session82f0.QPrototype.f10 w)
    (h24 : 0 ≤ E128Session82f0.QPrototype.f11 w)
    (h25 : 0 ≤ E128Session82f0.QPrototype.f12 w)
    (h26 : 0 ≤ E128Session82f0.QPrototype.f13 w)
    (h27 : 0 ≤ E128Session82f0.QPrototype.f14 w)
    (h28 : 0 ≤ E128Session82f0.QPrototype.f15 w)
    (h29 : 0 ≤ E128Session82f0.QPrototype.f16 w)
    (h30 : 0 ≤ E128Session82f0.QPrototype.f17 w)
    (h31 : 0 ≤ E128Session82f0.QPrototype.f18 w)
    (h32 : 0 ≤ E128Session82f0.QPrototype.f19 w)
    (h33 : 0 ≤ E128Session82f0.QPrototype.f20 w)
    (h34 : 0 ≤ E128Session82f0.QPrototype.path0 w)
    (h35 : 0 ≤ E128Session82f0.QPrototype.path1 w)
    (h36 : 0 ≤ E128Session82f0.QPrototype.path2 w)
    (h37 : 0 ≤ E128Session82f0.QPrototype.path3 w)
    (h38 : 0 ≤ E128Session82f0.QPrototype.path4 w)
    (h39 : 0 ≤ E128Session82f0.QPrototype.path5 w)
    (h40 : 0 ≤ E128Session82f0.QPrototype.path6 w) : E128Session82f0.QPrototype.Good w := by
  have hsource : ∀ r : Fin 28, 0 ≤ sourceFacet r w := by
    intro r
    fin_cases r
    · simpa [sourceFacet, tab] using h13
    · simpa [sourceFacet, tab] using h14
    · simpa [sourceFacet, tab] using h15
    · simpa [sourceFacet, tab] using h16
    · simpa [sourceFacet, tab] using h17
    · simpa [sourceFacet, tab] using h18
    · simpa [sourceFacet, tab] using h19
    · simpa [sourceFacet, tab] using h20
    · simpa [sourceFacet, tab] using h21
    · simpa [sourceFacet, tab] using h22
    · simpa [sourceFacet, tab] using h23
    · simpa [sourceFacet, tab] using h24
    · simpa [sourceFacet, tab] using h25
    · simpa [sourceFacet, tab] using h26
    · simpa [sourceFacet, tab] using h27
    · simpa [sourceFacet, tab] using h28
    · simpa [sourceFacet, tab] using h29
    · simpa [sourceFacet, tab] using h30
    · simpa [sourceFacet, tab] using h31
    · simpa [sourceFacet, tab] using h32
    · simpa [sourceFacet, tab] using h33
    · simpa [sourceFacet, tab] using h34
    · simpa [sourceFacet, tab] using h35
    · simpa [sourceFacet, tab] using h36
    · simpa [sourceFacet, tab] using h37
    · simpa [sourceFacet, tab] using h38
    · simpa [sourceFacet, tab] using h39
    · simpa [sourceFacet, tab] using h40
  have hs : leaf3System.Holds w := by
    intro r
    rw [leaf3_normal_eq]
    exact mul_nonneg (by norm_num) (hsource r)
  obtain ⟨t, hcap, hmass, henergy⟩ := leaf_sound leaf3System leaf3Graph leaf3Data fastLeaf3_checked w hw hs
  refine ⟨t, hcap, ?_, ?_⟩
  · simpa only [leaf3_mass_eq] using hmass
  · simpa only [leaf3_energy_eq, leaf3_mass_eq] using henergy


end E128Session82f0.Compact.FastResidual

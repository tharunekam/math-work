import TwoValueIntervalReal

open VegaTwoValues

/-- The support 2037 has singleton first class {0}. The intermediate knot
8/9 has two independently checked realizations; either interval can serve it. -/
private theorem actual2037 : Chain ⟨1,2036⟩ 0 1 1 1 :=
  Chain.glue (Chain.segment ⟨0,1,0,0⟩ ⟨8,9,593,8⟩ (by decide +kernel))
    (Chain.segment ⟨8,9,593,8⟩ ⟨1,1,624,13⟩ (by decide +kernel))

theorem original2037 (t : ℝ) (lo : 0≤t) (hi : t≤1) : Bound ⟨1,2036⟩ t :=
  original_certified_line _ actual2037 t lo hi

#print axioms original2037

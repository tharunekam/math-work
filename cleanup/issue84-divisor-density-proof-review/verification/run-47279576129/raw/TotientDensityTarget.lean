import A071324Statement

/-! The natural-density existence question associated to the membership inequality in OEIS A382837. -/

namespace A382837Density

def member (n : ℕ) : Prop := (n.totient : ℤ) < (n : ℤ) - A071324.chi n

noncomputable def frequency (N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter member).card : ℝ) / (N : ℝ)

def DensityExists : Prop := ∃ d : ℝ, Filter.Tendsto frequency Filter.atTop (nhds d)

end A382837Density

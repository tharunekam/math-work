module
prelude
public import RamseyHeightShift
public import Init.Omega

public section

namespace Erdos77RankCost

/-- Positive orders lie between the adjacent dyadic powers surrounding
their binary height. The upper factor 2 is strict even at exact powers. -/
theorem dyadic_factor_window (n : Nat) (pos : 0<n) :
    n≤2^height n ∧ 2^height n<2*n := by
  refine ⟨(height_le_iff n _).mp (Nat.le_refl _),?_⟩
  cases h : height n with
  | zero => change 1<2*n; omega
  | succ q =>
    have lower : 2^q<n := by
      by_cases no : n≤2^q
      · have fail := (height_le_iff n q).mpr no
        omega
      · omega
    rw [Nat.pow_succ]
    omega

end Erdos77RankCost

#print axioms Erdos77RankCost.dyadic_factor_window

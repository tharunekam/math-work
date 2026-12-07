module
prelude
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicSliceBudgets

/-- c is the cubic-coordinate dimension; w is the quadratic one. -/
theorem universal_dimension {m w c : Nat} (hw : m ≤ w) (hc : 2*m ≤ 3*c) :
    8*m+3*(w-m) ≤ 3*(m+w+c) := by omega

/-- Every slice has large kernel if the whole graph stores at most 3m+C dimensions. -/
theorem forced_nullity {m w c k C : Nat} (budget : m+w+c ≤ 3*m+C)
    (sliceRank : m ≤ c+k) : w-m ≤ C+k := by omega

/-- An independently known nearly full-rank slice converts a span excess to a price. -/
theorem bounded_kernel {m w c k : Nat} (lower : m ≤ w) (sliceRank : m ≤ c+k) :
    3*m+(w-m) ≤ m+w+c+k := by omega

/-- A cheap level cannot have quadratic span more than four thirds of the parameter
dimension except for the additive storage budget. -/
theorem quadratic_ceiling {m w c C : Nat} (budget : m+w+c ≤ 3*m+C)
    (schur : 2*m ≤ 3*c) : 3*w ≤ 4*m+3*C := by omega

end Erdos41.CubicSliceBudgets

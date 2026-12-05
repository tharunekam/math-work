import SparseEquivalence

namespace W58.Erdos86

/-- The exact original target reduced to finding sparse near-maximizers along
unbounded dimensions at every positive density precision. -/
theorem root : type_of% @Erdos86.erdos_86 := by
  apply MathFleet.W58.EmptySquare.root_iff_cofinal_sparse_witnesses.mpr
  -- Prove CofinalSparseWitnesses: this is equivalent to the unrestricted root.
  sorry

end W58.Erdos86

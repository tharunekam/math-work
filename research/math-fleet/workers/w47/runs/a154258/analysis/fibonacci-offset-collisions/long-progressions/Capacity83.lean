import AxisCapacity

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.SeparatedProgressions

private theorem table_83 : Table 83 5506469 36 := by decide +kernel

/-- Every strictly smaller positive multiple misses both full Fibonacci axes. -/
theorem free_83 {t : ℕ} (pos : 0<t) (small : t<66343) : AxisFree (t*83) := by
  exact short_multiple_free table_83
    (by rw [← Nat.fastFib_eq]; decide +kernel) (by decide)
    (by omega) (by omega)

/-- The next member of this progression forms a genuine axis gap. -/
theorem sharp_83 : ¬AxisFree (66343*83) := by
  intro clean
  apply clean.1 27 34
  simp only [← Nat.fastFib_eq]
  decide +kernel

#print axioms free_83
#print axioms sharp_83
end A154258.SeparatedProgressions

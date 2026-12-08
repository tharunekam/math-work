import AxisCapacity

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.SeparatedProgressions

private theorem table_67 : Table 67 119796 28 := by decide +kernel

/-- Every strictly smaller positive multiple misses both full Fibonacci axes. -/
theorem free_67 {t : ℕ} (pos : 0<t) (small : t<1788) : AxisFree (t*67) := by
  exact short_multiple_free table_67
    (by rw [← Nat.fastFib_eq]; decide +kernel) (by decide)
    (by omega) (by omega)

/-- The next member of this progression forms a genuine axis gap. -/
theorem sharp_67 : ¬AxisFree (1788*67) := by
  intro clean
  apply clean.1 17 26
  simp only [← Nat.fastFib_eq]
  decide +kernel

#print axioms free_67
#print axioms sharp_67
end A154258.SeparatedProgressions

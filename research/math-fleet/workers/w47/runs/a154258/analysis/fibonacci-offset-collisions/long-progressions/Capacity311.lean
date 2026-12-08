import AxisCapacity

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.SeparatedProgressions

private theorem table_311 : Table 311 2504715851609 63 := by decide +kernel

/-- Every strictly smaller positive multiple misses both full Fibonacci axes. -/
theorem free_311 {t : ℕ} (pos : 0<t) (small : t<8053748719) : AxisFree (t*311) := by
  exact short_multiple_free table_311
    (by rw [← Nat.fastFib_eq]; decide +kernel) (by decide)
    (by omega) (by omega)

/-- The next member of this progression forms a genuine axis gap. -/
theorem sharp_311 : ¬AxisFree (8053748719*311) := by
  intro clean
  apply clean.1 36 61
  simp only [← Nat.fastFib_eq]
  decide +kernel

#print axioms free_311
#print axioms sharp_311
end A154258.SeparatedProgressions

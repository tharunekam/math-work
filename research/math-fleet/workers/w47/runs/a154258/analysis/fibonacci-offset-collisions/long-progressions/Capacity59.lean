import AxisCapacity

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.SeparatedProgressions

private theorem table_59 : Table 59 54280 27 := by decide +kernel

/-- Every strictly smaller positive multiple misses both full Fibonacci axes. -/
theorem free_59 {t : ℕ} (pos : 0<t) (small : t<920) : AxisFree (t*59) := by
  exact short_multiple_free table_59
    (by rw [← Nat.fastFib_eq]; decide +kernel) (by decide)
    (by omega) (by omega)

/-- The next member of this progression forms a genuine axis gap. -/
theorem sharp_59 : ¬AxisFree (920*59) := by
  intro clean
  apply clean.2 4 13 (by decide) (by decide)
  simp only [← Nat.fastFib_eq]
  decide +kernel

#print axioms free_59
#print axioms sharp_59
end A154258.SeparatedProgressions

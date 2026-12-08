import AxisCapacity

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.SeparatedProgressions

private theorem table_886 : Table 886 354224848039678052630 102 := by decide +kernel

/-- Every strictly smaller positive multiple misses both full Fibonacci axes. -/
theorem free_886 {t : ℕ} (pos : 0<t) (small : t<399802311557198705) : AxisFree (t*886) := by
  exact short_multiple_free table_886
    (by rw [← Nat.fastFib_eq]; decide +kernel) (by decide)
    (by omega) (by omega)

/-- The next member of this progression forms a genuine axis gap. -/
theorem sharp_886 : ¬AxisFree (399802311557198705*886) := by
  intro clean
  apply clean.1 55 100
  simp only [← Nat.fastFib_eq]
  decide +kernel

#print axioms free_886
#print axioms sharp_886
end A154258.SeparatedProgressions

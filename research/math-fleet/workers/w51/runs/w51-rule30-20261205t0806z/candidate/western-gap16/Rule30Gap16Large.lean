import Rule30Gap16Packed

/-! G. P. J. W. Quint and Gemini located the possible period-32 doubling at
diagonal 87,867 in the positive-negative gate case. This certificate evaluates
the physical singleton orbit directly from its initial row. -/

namespace W51.Gap16Packed

set_option maxRecDepth 600000 in
set_option maxHeartbeats 900000000 in
theorem sixteen : verifies 16 87867 117324 = true := by decide +kernel

#print axioms sixteen

end W51.Gap16Packed

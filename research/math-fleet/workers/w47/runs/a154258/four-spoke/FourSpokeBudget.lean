import Mathlib

namespace W47FourSpoke

/- Exact arithmetic supporting certificates only, not the full conjecture. -/
theorem fourLarge :
    (31144894777375 : ℕ) < 31436482188338 := by decide

theorem fiveLarge :
    (6381836533920 : ℕ) < 6657793506607 := by decide

theorem sixLarge :
    (99790400068577044500000 : ℕ) < 109673394994126822686583 := by decide

theorem oneSmall :
    (1436680898783 : ℕ) < 1466277615826 := by decide

theorem twoSmall :
    (3731912 : ℕ) < 3806401 := by decide

theorem fourthHuge :
    (18 / 700000 : ℚ) < 1 / 38000 := by norm_num

#print axioms fourLarge
#print axioms fiveLarge
#print axioms sixLarge
#print axioms oneSmall
#print axioms twoSmall
#print axioms fourthHuge

end W47FourSpoke

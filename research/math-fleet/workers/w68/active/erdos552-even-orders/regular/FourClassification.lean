import FourNecessary
import OrderAddition
import FourRows15
import FourRows20
import FourRows25

namespace W68RegularOrder

private theorem four_base (n : ℕ) (lo : 15 ≤ n) (hi : n < 2 * 15) : HasOrder 4 n := by
  interval_cases n <;> first
    | exact hasOrder_four_15
    | exact hasOrder_four_16
    | exact hasOrder_four_17
    | exact hasOrder_four_18
    | exact hasOrder_four_19
    | exact hasOrder_four_20
    | exact hasOrder_four_21
    | exact hasOrder_four_22
    | exact hasOrder_four_23
    | exact hasOrder_four_24
    | exact hasOrder_four_25
    | exact hasOrder_four_26
    | exact hasOrder_four_27
    | exact hasOrder_four_28
    | exact hasOrder_four_29

/-- The complete order spectrum for four-regular graphs avoiding a four-cycle. -/
theorem four_iff (n : ℕ) : HasOrder 4 n ↔ n = 0 ∨ 15 ≤ n := by
  constructor
  · exact four_necessary
  · rintro (rfl | hn)
    · exact hasOrder_zero 4
    · exact hasOrder_of_band (by decide : 0 < 15) four_base n hn

/-- In particular degree four cannot witness any loss parameter in the
registered missing-order criterion for Erdős 552(ii). -/
theorem four_covers_registered_band {c n : ℕ} (lo : (4 + c + 1) ^ 2 ≤ n) :
    HasOrder 4 n := by
  apply (four_iff n).mpr
  right
  nlinarith

end W68RegularOrder

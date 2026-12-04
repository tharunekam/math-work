import SevenHigh
import SharpPackedChild0
import SharpPackedChild1
import SharpPackedRoot

/-! Mathematical interpretation of the separately kernel-checked pilot chunks. -/
set_option autoImplicit false

namespace SevenHigh.PackingPilot.Child0

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 63464 → False := by
  refine sharpSound C [] ?_ 64 [63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 63464 certificate checked
  intro A B hAB
  simp at hAB

end SevenHigh.PackingPilot.Child0

#print axioms SevenHigh.PackingPilot.Child0.excluded

namespace SevenHigh.PackingPilot.Child1

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [131071, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 131072 → False := by
  refine sharpSound C [] ?_ 64 [131071, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 131072 certificate checked
  intro A B hAB
  simp at hAB

end SevenHigh.PackingPilot.Child1

#print axioms SevenHigh.PackingPilot.Child1.excluded

namespace SevenHigh.PackingPilot.Root

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 7934 → False := by
  refine sharpSound C [([63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 63464), ([131071, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 131072)] ?_ 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934 certificate checked
  intro A B hAB hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hAB
  rcases hAB with h0 | h1
  · rcases h0 with ⟨rfl, rfl⟩
    exact SevenHigh.PackingPilot.Child0.excluded C hstate
  · rcases h1 with ⟨rfl, rfl⟩
    exact SevenHigh.PackingPilot.Child1.excluded C hstate

end SevenHigh.PackingPilot.Root

#print axioms SevenHigh.PackingPilot.Root.excluded
#print SevenHigh.PackingPilot.Root.excluded

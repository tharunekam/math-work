module
public import PackedWordLanes

@[expose] public section
namespace W844.PackedWordLanes

private theorem scale_repeat (field n : Nat) :
    65535 * repeatWord field n + field = field * 65536^n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    rw [repeatWord, Nat.pow_succ]
    calc
      65535 * (field + 65536 * repeatWord field n) + field
          = 65536 * (65535 * repeatWord field n + field) := by omega
      _ = 65536 * (field * 65536^n) := by rw [ih]
      _ = field * (65536^n * 65536) := by ac_rfl

/-- Build the fixed-word masks by a shift and division by the small
constant 65,535, independent of the number of words. -/
theorem repeat_closed (field n : Nat) :
    repeatWord field n = field * (2^(16*n)-1) / 65535 := by
  have scaled := scale_repeat field n
  rw [Nat.pow_mul]
  change repeatWord field n = field * (65536^n-1) / 65535
  rw [Nat.mul_sub, Nat.mul_one]
  omega

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.repeat_closed

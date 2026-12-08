import Lean

namespace SierpinskiBitmapRange17

/-- Test each set bit once. A surviving nonzero word at the fuel bound fails. -/
def checkSetBits (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, bits => decide (bits=0)
  | fuel+1, bits =>
    if bits=0 then true else
      accept bits.log2 && checkSetBits accept fuel (bits % (1 <<< bits.log2))

theorem checkSetBits_sound {accept : Nat → Bool} {fuel bits t : Nat}
    (hc : checkSetBits accept fuel bits = true) (hb : bits.testBit t = true) :
    accept t = true := by
  induction fuel generalizing bits with
  | zero =>
    have hzero : bits=0 := of_decide_eq_true hc
    simp [hzero] at hb
  | succ fuel ih =>
    by_cases hzero : bits=0
    · simp [hzero] at hb
    rw [checkSetBits, if_neg hzero] at hc
    obtain ⟨hhere,hrest⟩ := Bool.and_eq_true_iff.mp hc
    by_cases he : t=bits.log2
    · simpa only [he] using hhere
    have hle := (Nat.le_log2 hzero).mpr (Nat.ge_two_pow_of_testBit hb)
    have hlt : t < bits.log2 := by omega
    apply ih hrest
    simpa only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,hlt,decide_true,Bool.true_and] using hb

end SierpinskiBitmapRange17

import Lean

namespace SierpinskiBitmapRange17

/-- Binary lifting searches the high bit using fixed-width shifts, each of
which the pinned Lean kernel evaluates directly on natural-number literals. -/
def seekTop (bits : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | steps+1, acc =>
    let trial := acc + (1 <<< steps)
    if bits >>> trial = 0 then seekTop bits steps acc else seekTop bits steps trial

/-- The independent upper-bit guard makes the soundness theorem valid for
every depth, including depths too small for a supplied bitmap. -/
def checkedShiftBits (depth : Nat) (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, bits => decide (bits=0)
  | fuel+1, bits =>
    if bits=0 then true else
      let i := seekTop bits depth 0
      decide (bits < (1 <<< (i+1))) &&
        (accept i && checkedShiftBits depth accept fuel (bits % (1 <<< i)))

theorem checkedShiftBits_sound {depth : Nat} {accept : Nat → Bool} {fuel bits t : Nat}
    (hc : checkedShiftBits depth accept fuel bits = true) (hb : bits.testBit t = true) :
    accept t = true := by
  induction fuel generalizing bits with
  | zero =>
    have hzero : bits=0 := of_decide_eq_true hc
    simp [hzero] at hb
  | succ fuel ih =>
    by_cases hzero : bits=0
    · simp [hzero] at hb
    let i := seekTop bits depth 0
    have h : bits < (1 <<< (i+1)) ∧ accept i = true ∧
        checkedShiftBits depth accept fuel (bits % (1 <<< i)) = true := by
      simpa only [checkedShiftBits,if_neg hzero,i,Bool.and_eq_true,decide_eq_true_eq] using hc
    have hpow : bits < 2^(i+1) := by
      simpa only [Nat.shiftLeft_eq,Nat.one_mul] using h.1
    have val : 2^t ≤ bits := Nat.ge_two_pow_of_testBit hb
    have hle : t≤i := by
      by_contra too
      have step : i+1 ≤ t := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0<2) step
      omega
    by_cases he : t=i
    · simpa only [he] using h.2.1
    have lt : t<i := by omega
    apply ih h.2.2
    simpa only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,lt,decide_true,Bool.true_and] using hb

end SierpinskiBitmapRange17

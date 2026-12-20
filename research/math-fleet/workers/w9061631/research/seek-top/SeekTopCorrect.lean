import Lean

namespace SierpinskiSeekTop

def seekTop (bits : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | steps+1, acc =>
    let trial := acc + (1 <<< steps)
    if bits >>> trial = 0 then seekTop bits steps acc else seekTop bits steps trial

/-- Binary lifting returns the exact highest set bit whenever the supplied
interval of possible bit indices contains it. -/
theorem seekTop_spec {bits : Nat} (nonzero : bits ≠ 0) (depth acc : Nat)
    (lower : acc ≤ bits.log2) (upper : bits.log2 < acc + 2^depth) :
    seekTop bits depth acc = bits.log2 := by
  have threshold (i : Nat) : bits >>> i = 0 ↔ bits.log2 < i := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos i),Nat.log2_lt nonzero]
  induction depth generalizing acc with
  | zero =>
    change acc = bits.log2
    simp only [Nat.pow_zero] at upper
    omega
  | succ depth ih =>
    let j := acc + (1 <<< depth)
    change (if bits >>> j = 0 then seekTop bits depth acc else seekTop bits depth j) = bits.log2
    have half : (1 <<< depth : Nat)=2^depth := by rw [Nat.shiftLeft_eq,Nat.one_mul]
    by_cases test : bits >>> j=0
    · rw [if_pos test]
      apply ih acc lower
      have h := (threshold j).mp test
      simpa only [j,half] using h
    · rw [if_neg test]
      apply ih j
      · have h : ¬ bits.log2 < j := fun small => test ((threshold j).mpr small)
        omega
      · dsimp [j]
        rw [half]
        rw [Nat.pow_succ] at upper
        omega

theorem seekTop_eq_log2 {bits depth : Nat} (nonzero : bits≠0)
    (width : bits < 2^(2^depth)) : seekTop bits depth 0 = bits.log2 := by
  apply seekTop_spec nonzero depth 0 (Nat.zero_le _)
  simpa only [Nat.zero_add] using (Nat.log2_lt nonzero).mpr width

def oldPositions : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, bits =>
    if bits=0 then [] else bits.log2 :: oldPositions fuel (bits % 2^bits.log2)

def shiftedPositions (depth : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, bits =>
    if bits=0 then [] else
      let i := seekTop bits depth 0
      i :: shiftedPositions depth fuel (bits % 2^i)

/-- The submitted replacement produces exactly the same ordered list as the
original implementation on every bounded bitmap, including an exhausted fuel
counter and zero words. -/
theorem positions_eq {depth fuel bits : Nat} (width : bits < 2^(2^depth)) :
    shiftedPositions depth fuel bits = oldPositions fuel bits := by
  induction fuel generalizing bits with
  | zero => rfl
  | succ fuel ih =>
    by_cases z : bits=0
    · simp only [shiftedPositions,oldPositions,if_pos z]
    · rw [shiftedPositions,oldPositions,if_neg z,if_neg z]
      rw [seekTop_eq_log2 z width]
      exact congrArg (List.cons bits.log2) (ih (Nat.lt_of_le_of_lt (Nat.mod_le _ _) width))

end SierpinskiSeekTop

import Lean

/-! Binary traversal of the occupied positions of a natural-number bitmap.
Every division, shift and modulus is an operation in Lean's natural-number kernel. -/

namespace SierpinskiOccupied

def every (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, base, bits => if bits = 0 then true else f base
  | depth + 1, base, bits =>
    if bits = 0 then true else
    let half := 2 ^ depth
    let high := bits >>> half
    if high = 0 then every f depth base bits else
      every f depth base (bits % 2 ^ half) && every f depth (base + half) high

theorem sound (f : Nat → Bool) (depth base bits t : Nat) (ht : t < 2 ^ depth)
    (hb : bits.testBit t = true) (hc : every f depth base bits = true) :
    f (base + t) = true := by
  induction depth generalizing base bits t with
  | zero =>
    have nz : bits ≠ 0 := by
      intro h
      simp [h] at hb
    have hz : t = 0 := by
      simp only [Nat.pow_zero] at ht
      omega
    simpa only [hz, Nat.add_zero] using (show f base = true by simpa only [every, if_neg nz] using hc)
  | succ depth ih =>
    have nz : bits ≠ 0 := by
      intro h
      simp [h] at hb
    let half := 2 ^ depth
    have hh : t < half * 2 := by simpa only [half, Nat.pow_succ] using ht
    change (if bits = 0 then true else if bits >>> half = 0 then every f depth base bits else
      every f depth base (bits % 2^half) && every f depth (base+half) (bits >>> half)) = true at hc
    rw [if_neg nz] at hc
    by_cases highZero : bits >>> half = 0
    · have hlow : t < half := by
        by_cases h : t < half
        · exact h
        · have ge : half ≤ t := Nat.le_of_not_gt h
          have he : (bits >>> half).testBit (t-half) = true := by
            simpa only [Nat.testBit_shiftRight, Nat.add_sub_of_le ge] using hb
          simp [highZero] at he
      rw [if_pos highZero] at hc
      exact ih base bits t hlow hb hc
    · have branches : every f depth base (bits % 2 ^ half) = true ∧
            every f depth (base+half) (bits >>> half) = true := by
        rw [if_neg highZero] at hc
        exact Bool.and_eq_true_iff.mp hc
      by_cases h : t < half
      · have bit : (bits % 2 ^ half).testBit t = true := by
          simpa only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and] using hb
        exact ih base _ t h bit branches.1
      · have hle : half ≤ t := Nat.le_of_not_gt h
        have hsub : t-half < half := by omega
        have bit : (bits >>> half).testBit (t-half) = true := by
          simpa only [Nat.testBit_shiftRight,Nat.add_sub_of_le hle] using hb
        have good := ih (base+half) _ (t-half) hsub bit branches.2
        simpa only [Nat.add_assoc,Nat.add_sub_of_le hle] using good

end SierpinskiOccupied

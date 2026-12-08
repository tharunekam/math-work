import Init

/-! A kernel certificate for the first 65,536 terms of the pure and triple seed progression. -/
namespace SeedProgressionBound

set_option exponentiation.threshold 800000
set_option maxRecDepth 4096

def candidate (k : Nat) := 1 + 524288*k

/-- A balanced product of 2^depth consecutive progression terms beginning at first. -/
def blockProduct : Nat → Nat → Nat
  | 0, first => candidate first
  | d+1, first => blockProduct d first * blockProduct d (first+2^d)

theorem term_dvd {d first offset : Nat} (bound : offset < 2^d) :
    candidate (first+offset) ∣ blockProduct d first := by
  induction d generalizing first offset with
  | zero =>
    have z : offset = 0 := by simpa using bound
    simp only [z, Nat.add_zero, blockProduct, Nat.dvd_refl]
  | succ d ih =>
    rw [Nat.pow_succ] at bound
    by_cases small : offset < 2^d
    · exact Nat.dvd_trans (ih small) (Nat.dvd_mul_right _ _)
    · have h := ih (first := first+2^d) (show offset-2^d < 2^d by omega)
      rw [show first+2^d+(offset-2^d) = first+offset by omega] at h
      exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)

structure Clean (segment : Nat) : Prop where
  coprime : Nat.gcd (blockProduct 12 (1+4096*segment)) (53^786432+1) = 1

-- Each declaration checks one gcd for 4,096 progression terms.
macro "certify_segment " name:ident " at " index:num : command =>
  `(theorem $name : Clean $index := ⟨by decide +kernel⟩)

set_option maxHeartbeats 0

certify_segment segment00 at 0
certify_segment segment01 at 1
certify_segment segment02 at 2
certify_segment segment03 at 3
certify_segment segment04 at 4
certify_segment segment05 at 5
certify_segment segment06 at 6
certify_segment segment07 at 7

end SeedProgressionBound

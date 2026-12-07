module
public import WordMaskQuotient

@[expose] public section
namespace W844.PackedWordLanes

/-- Make one common word-of-ones mask for an arbitrary number of 16-bit words.
The stage fields are multiples of it and are shared within each popcount. -/
def wordOnes (n : Nat) := (2^(16*n)-1)/65535

theorem repeat_ones (field n : Nat) : repeatWord field n = field * wordOnes n := by
  have mul (k : Nat) : repeatWord field k = field * repeatWord 1 k := by
    induction k with
    | zero => simp [repeatWord]
    | succ k ih =>
      simp only [repeatWord, Nat.mul_add, Nat.mul_one, ih]
      ac_rfl
  have one := repeat_closed 1 n
  rw [Nat.one_mul] at one
  exact (mul n).trans (congrArg (field * ·) one)

/-- Truncate the last word before the four parallel additions. -/
def packedChunk (x width : Nat) : Nat :=
  if width = 0 then 0 else
  let ones := wordOnes ((width+15)/16)
  let masked := x &&& (2^width-1)
  let a := step 1 (0x5555*ones) (0xaaaa*ones) masked
  let b := step 2 (0x3333*ones) (0xcccc*ones) a
  let c := step 4 (0x0f0f*ones) (0xf0f0*ones) b
  step 8 (0x00ff*ones) (0xff00*ones) c % 65535

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.repeat_ones

module
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Omega

@[expose] public section
namespace W844.PackedWordLanes

/-- Encode the same 16-bit field at each word. -/
def repeatWord (field : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => field + 65536 * repeatWord field n

def step (distance low high data : Nat) : Nat :=
  (data &&& low) + (data &&& high) / 2^distance

abbrev Shift (r : Nat) : Prop := r=1 ∨ r=2 ∨ r=4 ∨ r=8

theorem and_append (a b u v : Nat) (ha : a<65536) (hb : b<65536) :
    (a+65536*u) &&& (b+65536*v) = (a &&& b) + 65536*(u &&& v) := by
  let x := a+65536*u
  let y := b+65536*v
  have xlo : x % 65536 = a := by dsimp [x]; omega
  have ylo : y % 65536 = b := by dsimp [y]; omega
  have xhi : x / 65536 = u := by dsimp [x]; omega
  have yhi : y / 65536 = v := by dsimp [y]; omega
  have lo : (x &&& y) % 65536 = a &&& b := by
    change (x &&& y) % 2^16 = _
    rw [Nat.and_mod_two_pow]
    change (x % 65536) &&& (y % 65536) = _
    rw [xlo, ylo]
  have hi : (x &&& y) / 65536 = u &&& v := by
    change (x &&& y) / 2^16 = _
    rw [Nat.and_div_two_pow]
    change (x / 65536) &&& (y / 65536) = _
    rw [xhi, yhi]
  have split := Nat.mod_add_div (x &&& y) 65536
  rw [lo, hi] at split
  exact split.symm

theorem repeat_divisible (field r n : Nat) (hr : Shift r) (hf : field % 2^r = 0) :
    repeatWord field n % 2^r = 0 := by
  cases n with
  | zero => simp [repeatWord]
  | succ n =>
    unfold repeatWord
    rcases hr with h|h|h|h <;> subst r <;> omega

theorem step_append (a u b v c w r : Nat) (hr : Shift r) (ha : a < 65536)
    (hb : b < 65536) (hc : c < 65536) (hw : w % 2^r = 0) :
    step r (b+65536*v) (c+65536*w) (a+65536*u) =
      step r b c a + 65536 * step r v w u := by
  have hz : (u &&& w) % 2^r = 0 := by rw [Nat.and_mod_two_pow,hw,Nat.and_zero]
  unfold step
  rw [and_append a b u v ha hb,and_append a c u w ha hc]
  rcases hr with h|h|h|h <;> subst r <;> omega

theorem word_step_bound (data r low high : Nat)
    (hb : low + high/2^r < 65536) : step r low high data < 65536 := by
  have hlo : data &&& low ≤ low := Nat.and_le_right
  have mask_le : data &&& high ≤ high := Nat.and_le_right
  have hhi : (data &&& high) / 2^r ≤ high / 2^r := Nat.div_le_div_right mask_le
  unfold step
  omega

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.and_append
#print axioms W844.PackedWordLanes.step_append

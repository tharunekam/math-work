module
public import WordCountBlock

@[expose] public section
namespace W844.PackedWordLanes

/-- Apply the same four paired-field sums to every 16-bit word in parallel. -/
def collectWide (n data : Nat) : Nat :=
  let a := step 1 (repeatWord 0x5555 n) (repeatWord 0xaaaa n) data
  let b := step 2 (repeatWord 0x3333 n) (repeatWord 0xcccc n) a
  let c := step 4 (repeatWord 0x0f0f n) (repeatWord 0xf0f0 n) b
  step 8 (repeatWord 0x00ff n) (repeatWord 0xff00 n) c

private theorem step_word (a u n r low high : Nat) (hr : Shift r) (ha : a < 65536)
    (hl : low < 65536) (hh : high < 65536) (hz : high % 2^r = 0) :
    step r (repeatWord low (n+1)) (repeatWord high (n+1)) (a+65536*u) =
    step r low high a + 65536 * step r (repeatWord low n) (repeatWord high n) u :=
  step_append a u low (repeatWord low n) high (repeatWord high n) r hr ha hl hh
    (repeat_divisible high r n hr hz)

theorem collectWide_append (a u n : Nat) (ha : a < 65536) :
    collectWide (n+1) (a+65536*u) = collect a + 65536 * collectWide n u := by
  simp only [collectWide, collect]
  rw [step_word (r := 1) (low := 0x5555) (high := 0xaaaa) (hr := by decide)
    (ha := ha) (hl := by decide) (hh := by decide) (hz := by decide)]
  rw [step_word (r := 2) (low := 0x3333) (high := 0xcccc) (hr := by decide)
    (ha := word_step_bound _ 1 0x5555 0xaaaa (by decide))
    (hl := by decide) (hh := by decide) (hz := by decide)]
  rw [step_word (r := 4) (low := 0x0f0f) (high := 0xf0f0) (hr := by decide)
    (ha := word_step_bound _ 2 0x3333 0xcccc (by decide))
    (hl := by decide) (hh := by decide) (hz := by decide)]
  rw [step_word (r := 8) (low := 0x00ff) (high := 0xff00) (hr := by decide)
    (ha := word_step_bound _ 4 0x0f0f 0xf0f0 (by decide))
    (hl := by decide) (hh := by decide) (hz := by decide)]

/-- Ordinary sum of the popcounts computed separately in each finite word. -/
def wordTotal (n x : Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => collect (x % 65536) + wordTotal k (x / 65536)

theorem collectWide_mod (n x : Nat) :
    collectWide n x % 65535 = wordTotal n x % 65535 := by
  induction n generalizing x with
  | zero => simp [collectWide, step, repeatWord, wordTotal]
  | succ k ih =>
    have hx : x % 65536 + 65536 * (x / 65536) = x := Nat.mod_add_div x 65536
    have next := collectWide_append (x % 65536) (x / 65536) k (Nat.mod_lt _ (by decide))
    rw [hx] at next
    rw [next, wordTotal]
    have tail := ih (x / 65536)
    omega

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.collectWide_append
#print axioms W844.PackedWordLanes.collectWide_mod

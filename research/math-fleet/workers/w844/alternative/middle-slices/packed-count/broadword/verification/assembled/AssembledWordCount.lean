module
public import Std

@[expose] public section
namespace W844.PrefixPlaneSums
def rank (mask : Nat) : Nat → Nat
  | 0 => 0
  | width + 1 => rank mask width + (mask.testBit width).toNat

theorem rank_zero (width : Nat) : rank 0 width = 0 := by
  induction width with
  | zero => rfl
  | succ k ih => simp [rank, ih]

end W844.PrefixPlaneSums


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

namespace W844.PackedWordLanes

def collect (data : Nat) : Nat :=
  let a := step 1 0x5555 0xaaaa data
  let b := step 2 0x3333 0xcccc a
  let c := step 4 0x0f0f 0xf0f0 b
  step 8 0x00ff 0xff00 c

def Valid (a n : Nat) : Prop := ∀ x, a ≤ x → x < a+n →
  collect x = W844.PrefixPlaneSums.rank x 16

def test (a n : Nat) : Bool :=
  (List.range n).all (fun i => Nat.beq (collect (a+i)) (W844.PrefixPlaneSums.rank (a+i) 16))

theorem valid_of_test (a n : Nat) (checked : test a n = true) : Valid a n := by
  intro x lo hi
  have h := (List.all_eq_true.mp checked) (x-a) (List.mem_range.mpr (by omega))
  change ((collect (a+(x-a))).beq (W844.PrefixPlaneSums.rank (a+(x-a)) 16)) = true at h
  rw [show a+(x-a)=x by omega] at h
  exact Nat.eq_of_beq_eq_true h

theorem valid_join (a n m : Nat) (lhs : Valid a n) (rhs : Valid (a+n) m) :
    Valid a (n+m) := by
  intro x lo hi
  by_cases middle : x < a+n
  · exact lhs x lo middle
  · exact rhs x (by omega) (by omega)

end W844.PackedWordLanes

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

namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

def byteCount (x : Nat) : Nat :=
  step 4 0x0f 0xf0 (step 2 0x33 0xcc (step 1 0x55 0xaa x))

private theorem byte_bound {x r low high : Nat} (h : low+high/2^r < 256) :
    step r low high x < 256 := by
  have h₁ : x &&& low ≤ low := Nat.and_le_right
  have h₂ : x &&& high ≤ high := Nat.and_le_right
  have h₃ : (x &&& high) / 2^r ≤ high / 2^r := Nat.div_le_div_right h₂
  unfold step
  omega

private theorem byte_and (a b u v : Nat) (ha : a < 256) (hb : b < 256) :
    (a+256*u) &&& (b+256*v) = (a &&& b) + 256*(u &&& v) := by
  let x := a+256*u
  let y := b+256*v
  have xlo : x % 256 = a := by dsimp [x]; omega
  have ylo : y % 256 = b := by dsimp [y]; omega
  have xhi : x / 256 = u := by dsimp [x]; omega
  have yhi : y / 256 = v := by dsimp [y]; omega
  have lo : (x &&& y) % 256 = a &&& b := by
    change (x &&& y) % 2^8 = _
    rw [Nat.and_mod_two_pow]
    change (x % 256) &&& (y % 256) = _
    rw [xlo, ylo]
  have hi : (x &&& y) / 256 = u &&& v := by
    change (x &&& y) / 2^8 = _
    rw [Nat.and_div_two_pow]
    change (x / 256) &&& (y / 256) = _
    rw [xhi, yhi]
  have split := Nat.mod_add_div (x &&& y) 256
  rw [lo, hi] at split
  exact split.symm

private theorem byte_step (a b low high r : Nat)
    (hr : Shift r) (ha : a < 256) (hl : low < 256) (hh : high < 256)
    (hw : high % 2^r = 0) :
    step r (low + 256*low) (high + 256*high) (a+256*b) =
    step r low high a + 256 * step r low high b := by
  have hz : (b &&& high) % 2^r = 0 := by rw [Nat.and_mod_two_pow,hw,Nat.and_zero]
  unfold step
  rw [byte_and a low b low ha hl,byte_and a high b high ha hh]
  rcases hr with h|h|h|h <;> subst r <;> omega

private theorem byte_mask (a : Nat) (ha : a < 256) : a &&& 255 = a := by
  change a &&& (2^8-1) = a
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

private theorem final_pair (a b : Nat) (ha : a < 256) (hb : b < 256) :
    step 8 0x00ff 0xff00 (a + 256*b) = a+b := by
  unfold step
  change ((a+256*b) &&& (255+256*0)) + ((a+256*b) &&& (0+256*255))/256 = a+b
  rw [byte_and a 255 b 0 ha (by decide), byte_and a 0 b 255 ha (by decide)]
  simp [byte_mask a ha, byte_mask b hb]

theorem collect_bytes (a b : Nat) (ha : a < 256) :
    collect (a + 256*b) = byteCount a + byteCount b := by
  simp only [collect, byteCount]
  rw [byte_step a b 0x55 0xaa 1 (by decide) ha (by decide) (by decide) (by decide)]
  rw [byte_step _ _ 0x33 0xcc 2 (by decide) (byte_bound (by decide))
    (by decide) (by decide) (by decide)]
  rw [byte_step _ _ 0x0f 0xf0 4 (by decide) (byte_bound (by decide))
    (by decide) (by decide) (by decide)]
  exact final_pair _ _ (byte_bound (by decide)) (byte_bound (by decide))

private theorem byte_values : ∀ i < 256, byteCount i = rank i 8 := by
  have chk : (List.range 256).all (fun i => (byteCount i).beq (rank i 8)) = true := by
    decide +kernel
  intro i small
  exact Nat.eq_of_beq_eq_true ((List.all_eq_true.mp chk) i (List.mem_range.mpr small))

/-- One 256-entry byte check suffices for all 65,536 two-byte words. -/
theorem all_words : Valid 0 65536 := by
  intro x _ small
  have low : x % 256 < 256 := Nat.mod_lt _ (by decide)
  have high : x / 256 < 256 := by omega
  have split := collect_bytes (x % 256) (x / 256) low
  rw [Nat.mod_add_div] at split
  rw [split, byte_values _ low, byte_values _ high]
  have slide (a b : Nat) : rank x (a+b) = rank x a + rank (x >>> a) b := by
    induction b with
    | zero => simp [rank]
    | succ b ih =>
      change rank x (a+b) + (x.testBit (a+b)).toNat =
        rank x a + (rank (x >>> a) b + ((x >>> a).testBit b).toNat)
      rw [ih, Nat.testBit_shiftRight, Nat.add_assoc]
  have head (k : Nat) (hk : k ≤ 8) : rank (x%256) k = rank x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have lt : k < 8 := by omega
      change rank (x%2^8) k + ((x%2^8).testBit k).toNat = _
      rw [ih (by omega), Nat.testBit_mod_two_pow]
      simp [rank, lt]
  rw [head 8 (by decide)]
  have s := (slide 8 8).symm
  rw [Nat.shiftRight_eq_div_pow] at s
  exact s

end W844.PackedWordLanes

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

namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

private theorem slide (x a b : Nat) :
    rank x (a+b) = rank x a + rank (x >>> a) b := by
  induction b with
  | zero => simp [rank]
  | succ b ih =>
    change rank x (a+b) + (x.testBit (a+b)).toNat =
      rank x a + (rank (x >>> a) b + ((x >>> a).testBit b).toNat)
    rw [ih, Nat.testBit_shiftRight, Nat.add_assoc]

private theorem mod_prefix (x m n : Nat) (h : m ≤ n) :
    rank (x % 2^n) m = rank x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m < n := by omega
    simp [rank, ih (by omega), Nat.testBit_mod_two_pow, hm]

private theorem rank_bound (x m : Nat) : rank x m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    unfold rank
    cases x.testBit m <;> simp_all [Bool.toNat] <;> omega

private theorem rank_padded (x m k : Nat) (small : x < 2^m) (size : m ≤ k) :
    rank x k = rank x m := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le size
  rw [slide]
  have shifted : x >>> m = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt small
  rw [shifted, rank_zero, Nat.add_zero]

theorem wordTotal_rank (all : Valid 0 65536) (m x : Nat) :
    wordTotal m x = rank x (16*m) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [wordTotal, all (x%65536) (Nat.zero_le _) (Nat.mod_lt _ (by decide)), ih]
    have h := slide x 16 (16*m)
    rw [show 16*(m+1) = 16+16*m by omega, h]
    have lower := mod_prefix x 16 16 (Nat.le_refl _)
    change rank (x % 65536) 16 = rank x 16 at lower
    rw [lower, Nat.shiftRight_eq_div_pow]

/-- For a canonical window below 65,535 bits, residue modulo 65,535
recovers the exact population, including a partially filled upper word. -/
theorem packed_rank (all : Valid 0 65536) (n x : Nat)
    (cap : n < 65535) (small : x < 2^n) :
    collectWide ((n+15)/16) x % 65535 = rank x n := by
  rw [collectWide_mod, wordTotal_rank all, rank_padded x n _ small (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (rank_bound x n) cap)

end W844.PackedWordLanes

namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

private theorem rank_mod (x n k : Nat) (small : k ≤ n) :
    rank (x%2^n) k = rank x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k < n := by omega
    simp [rank, ih (by omega), Nat.testBit_mod_two_pow, lt]

/-- Exact unrestricted-data popcount below a 65,535-bit window.
Its computation uses eight fixed-field masks and one shared word-of-ones. -/
theorem packedChunk_eq (x width : Nat) (bounded : width < 65535) :
    packedChunk x width = rank x width := by
  by_cases zero : width=0
  · subst width
    simp [packedChunk, rank]
  · have equal := packed_rank all_words width (x%2^width) bounded (Nat.mod_lt _ (Nat.two_pow_pos _))
    simp only [collectWide, repeat_ones] at equal
    simp only [packedChunk, if_neg zero, Nat.and_two_pow_sub_one_eq_mod]
    exact equal.trans (rank_mod x width width (Nat.le_refl _))

end W844.PackedWordLanes

namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

private theorem rank_split (mask left right : Nat) :
    rank mask (left + right) = rank mask left + rank (mask >>> left) right := by
  induction right with
  | zero => simp [rank]
  | succ right ih =>
    change rank mask (left + right) + (mask.testBit (left + right)).toNat =
      rank mask left + (rank (mask >>> left) right + ((mask >>> left).testBit right).toNat)
    rw [ih, Nat.testBit_shiftRight, Nat.add_assoc]

/-- A structural fuel bound counts the consecutive word-sized windows. -/
def countBlocks : Nat → Nat → Nat → Nat
  | 0, mask, width => packedChunk mask width
  | fuel + 1, mask, width =>
    if width ≤ 65520 then packedChunk mask width
    else packedChunk mask 65520 + countBlocks fuel (mask >>> 65520) (width - 65520)

private theorem countBlocks_eq (fuel mask width : Nat)
    (capacity : width ≤ 65520 * (fuel + 1)) :
    countBlocks fuel mask width = rank mask width := by
  induction fuel generalizing mask width with
  | zero => exact packedChunk_eq mask width (by omega)
  | succ fuel ih =>
    rw [countBlocks]
    split
    · rename_i small
      exact packedChunk_eq mask width (by omega)
    · rename_i large
      rw [packedChunk_eq _ _ (by decide), ih _ _ (by omega)]
      have transport := rank_split mask 65520 (width - 65520)
      have shape : 65520 + (width - 65520) = width := by omega
      rw [shape] at transport
      exact transport.symm

/-- Every requested width uses only its quotient number of 65,520-bit windows. -/
def packedCount (mask width : Nat) : Nat := countBlocks (width / 65520) mask width

theorem packedCount_eq (mask width : Nat) : packedCount mask width = rank mask width :=
  countBlocks_eq (width / 65520) mask width (by omega)

end W844.PackedWordLanes


#print axioms W844.PackedWordLanes.packedCount_eq

module
public import WordCountBlock

@[expose] public section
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
#print axioms W844.PackedWordLanes.collect_bytes
#print axioms W844.PackedWordLanes.all_words

module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeGReplay

@[expose] public section

namespace W51.TwoSpike

open Ruliology.CellularAutomata.Rule30MassCounterexamples (feed feedTable)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs
  (strip advance mask)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay
  (drive drive_strip drive_shift packedStep packedDrive)

/- The sponsor packs 44 active sites into 48-bit lanes. Here 60 active sites
and the two feed bits fit in each 64-bit digit. The original packed update and
the original physical strip are reused at their public definitions. -/

def digit (x i : Nat) := (x >>> (64*i)) % 2^62

private theorem digit_bit (x i j : Nat) (h : j<62) :
    (digit x i).testBit j = x.testBit (64*i+j) := by
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true h, Bool.true_and]

private theorem high_zero (x i j : Nat) (h : 62≤j) :
    (digit x i).testBit j = false := by
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<2^62))
    (Nat.pow_le_pow_right (by decide : 0<2) h))

private theorem packed_step (m f x i t : Nat)
    (hm : digit m i = mask 60) (hf : digit f i = feed (t+1)) :
    digit (packedStep m f x) i = advance 60 t (digit x i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j<62
  · have mbit := congrArg (fun v : Nat => v.testBit j) hm
    have fbit := congrArg (fun v : Nat => v.testBit j) hf
    change (digit m i).testBit j = (mask 60).testBit j at mbit
    change (digit f i).testBit j = (feed (t+1)).testBit j at fbit
    rw [digit_bit _ _ _ inside] at mbit fbit ⊢
    change (((x ^^^ ((x <<< 1) ||| (x <<< 2))) &&& m) ||| f).testBit (64*i+j) = _
    simp only [advance, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, mbit, fbit]
    by_cases feedBit : j<2
    · have masked : (mask 60).testBit j = false := by
        simp only [mask, Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬2≤j), Bool.false_and]
      simp only [masked, Bool.and_false, Bool.false_or]
    · simp only [Nat.testBit_shiftLeft, decide_eq_true (by omega : 1≤64*i+j),
        decide_eq_true (by omega : 2≤64*i+j), decide_eq_true (by omega : 1≤j),
        decide_eq_true (by omega : 2≤j), Bool.true_and,
        digit_bit _ _ _ inside, digit_bit _ _ _ (by omega : j-1<62),
        digit_bit _ _ _ (by omega : j-2<62),
        show 64*i+j-1=64*i+(j-1) by omega, show 64*i+j-2=64*i+(j-2) by omega]
  · have hj : 62≤j := by omega
    have hmz : (mask 60).testBit j = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : mask 60<2^62) (Nat.pow_le_pow_right (by decide : 0<2) hj))
    have hfz : (feed (t+1)).testBit j = false := by
      rw [← hf]
      exact high_zero f i j hj
    simp only [high_zero _ _ _ hj, advance, Nat.testBit_or, Nat.testBit_and, hmz, hfz,
      Bool.and_false, Bool.false_or]

private theorem packed_run (m unit x i t k : Nat)
    (hm : digit m i = mask 60)
    (hf : ∀ t, digit (unit * feed (t+1)) i = feed (t+1)) :
    digit (packedDrive m unit k t x) i = drive 60 k t (digit x i) := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    rw [packedDrive, ih, drive, packed_step m _ x i t hm (hf t)]

structure Block where
  stride : Nat
  count : Nat
  data : Nat

def Block.unit (b : Block) := (2^(64*b.count)-1)/(2^64-1)
def Block.masks (b : Block) := b.unit * mask 60
def Block.starts (b : Block) := b.data % 2^(64*b.count)

structure Verified (b : Block) : Prop where
  phase : b.stride%28=0
  masks : ∀ i : Fin b.count, digit b.masks i.val = mask 60
  feeds : ∀ i : Fin b.count, ∀ f : Fin 4, digit (b.unit*f.val) i.val=f.val
  links : packedDrive b.masks b.unit b.stride 0 b.starts = b.data >>> 64

private theorem first_digit (b : Block) (i : Nat) (h : i<b.count) :
    digit b.starts i = digit b.data i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Block.starts, digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases inside : j<62
  · simp [inside, show 64*i+j<64*b.count by omega]
  · simp [inside]

private theorem next_digit (x i : Nat) : digit (x >>> 64) i = digit x (i+1) := by
  simp only [digit, ← Nat.shiftRight_add, show 64+64*i=64*(i+1) by omega]

private theorem feed_bound (t : Nat) : feed t < 4 := by
  have h : ∀ j : Fin 28, feedTable[j.val]! < 4 := by decide +kernel
  exact h ⟨t%28, by omega⟩

/-- One verified block joins the genuine physical strip at any common feed phase. -/
theorem physical_block (b : Block) (ok : Verified b) (q start : Nat)
    (phase : start%28=0) (initial : strip q 60 start = digit b.data 0) :
    strip q 60 (start+b.count*b.stride) = digit b.data b.count := by
  have all (i : Nat) (bound : i≤b.count) : strip q 60 (start+i*b.stride)=digit b.data i := by
    induction i with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using initial
    | succ i ih =>
      have inside : i<b.count := by omega
      have rem0 : (i*b.stride)%28=0 := by rw [Nat.mul_mod, ok.phase]; simp
      have phase0 : (start+i*b.stride)%28=0 := by omega
      have transition := packed_run b.masks b.unit b.starts i 0 b.stride
        (ok.masks ⟨i,inside⟩) (fun t => ok.feeds ⟨i,inside⟩ ⟨_,feed_bound (t+1)⟩)
      rw [ok.links, next_digit, first_digit b i inside] at transition
      have shift := drive_shift 60 (digit b.data i) 0 b.stride (start+i*b.stride) phase0
      rw [Nat.add_zero] at shift
      calc
        strip q 60 (start+(i+1)*b.stride) =
            strip q 60 ((start+i*b.stride)+b.stride) := by
              rw [Nat.succ_mul, Nat.add_assoc]
        _ = drive 60 b.stride (start+i*b.stride) (strip q 60 (start+i*b.stride)) :=
              (drive_strip 60 q (start+i*b.stride) b.stride).symm
        _ = digit b.data (i+1) := by rw [ih (by omega), shift, ← transition]
  exact all b.count (Nat.le_refl _)

#print axioms physical_block

end W51.TwoSpike

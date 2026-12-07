import Init

/-! Byte-table population counts for the bounded adjacency rows. -/
namespace W402.PackedDegrees

/-- The number of successful tests at the indices strictly below a width. -/
def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally p n + (p n).toNat

private theorem tally_congr (p q : Nat → Bool) (n : Nat)
    (agree : ∀ i < n, p i = q i) : tally p n = tally q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih (fun i hi => agree i (by omega)), agree n (by omega)]

private theorem tally_empty (p : Nat → Bool) (n : Nat)
    (empty : ∀ i < n, p i = false) : tally p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [tally, ih (fun i hi => empty i (by omega)), empty n (by omega)]

private theorem tally_add (p : Nat → Bool) (a b : Nat) :
    tally p (a+b) = tally p a + tally (fun i => p (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change tally p (a+b) + (p (a+b)).toNat =
      tally p a + (tally (fun i => p (a+i)) b + (p (a+b)).toNat)
    rw [ih, Nat.add_assoc]

def byteCount (v : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*v)) % 16

private theorem table_checked : ∀ v : Fin 256, byteCount v.val = tally v.val.testBit 8 := by
  decide +kernel

private theorem byte_correct (x shift : Nat) :
    byteCount ((x >>> shift) % 256) = tally (fun i => x.testBit (shift+i)) 8 := by
  let v : Fin 256 := ⟨(x >>> shift) % 256, Nat.mod_lt _ (by decide)⟩
  change byteCount v.val = _
  rw [table_checked v]
  apply tally_congr
  intro i hi
  change (((x >>> shift) % 2^8).testBit i) = x.testBit (shift+i)
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]

/-- Population count of the low 24 bits, evaluated with three independent table reads. -/
def low24 (x : Nat) : Nat :=
  byteCount ((x >>> 0) % 256) + byteCount ((x >>> 8) % 256) + byteCount ((x >>> 16) % 256)

theorem low24_correct (x : Nat) : low24 x = tally x.testBit 24 := by
  rw [low24, byte_correct x 0, byte_correct x 8, byte_correct x 16]
  simp only [Nat.zero_add]
  have first := tally_add x.testBit 8 8
  have second := tally_add x.testBit 16 8
  calc
    _ = tally x.testBit 16 + tally (fun i => x.testBit (16+i)) 8 :=
      congrArg (fun value => value + tally (fun i => x.testBit (16+i)) 8) first.symm
    _ = tally x.testBit 24 := second.symm

/-- Clipping the input first gives the exact degree among the named vertices. -/
theorem low24_cut (x width : Nat) (bound : width ≤ 24) :
    low24 (x % 2^width) = tally x.testBit width := by
  rw [low24_correct]
  let test := (x % 2^width).testBit
  have low : tally test width = tally x.testBit width := by
    apply tally_congr
    intro i hi
    change (x % 2^width).testBit i = x.testBit i
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have tail : tally (fun i => test (width+i)) (24-width) = 0 := by
    apply tally_empty
    intro i _
    change (x % 2^width).testBit (width+i) = false
    rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega : ¬width+i<width), Bool.false_and]
  change tally test 24 = _
  calc
    tally test 24 = tally test (width+(24-width)) := by rw [show width+(24-width)=24 by omega]
    _ = tally test width + tally (fun i => test (width+i)) (24-width) := tally_add test width (24-width)
    _ = tally x.testBit width := by rw [low, tail, Nat.add_zero]

/-- Wider inputs retain the direct specification used to count arbitrary predicates. -/
def countBelow (x width : Nat) : Nat :=
  if width ≤ 24 then low24 (x % 2^width) else tally x.testBit width

theorem countBelow_correct (x width : Nat) : countBelow x width = tally x.testBit width := by
  by_cases small : width ≤ 24
  · exact (if_pos small).trans (low24_cut x width small)
  · exact if_neg small

end W402.PackedDegrees

#print axioms W402.PackedDegrees.low24_correct
#print axioms W402.PackedDegrees.low24_cut

#print axioms W402.PackedDegrees.countBelow_correct

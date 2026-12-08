import FlipBytes

namespace Original

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

structure Packet where
  page : Nat → Nat
  opTree : Nat
  oldTree : Nat
  mapTree : Nat
  pathTree : Nat
  keepTree : Nat

def Packet.byte (p : Packet) (offset : Nat) : Nat :=
  digit 8 (p.page (offset/512)) (offset%512)

def Packet.bit (p : Packet) (offset : Nat) : Nat :=
  digit 1 (p.byte (offset / 8)) (7 - offset % 8)

def Packet.symbol (p : Packet) (tree : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0, offset)
  | fuel+1, offset, node =>
    let branch := digit 8 tree (2*node + p.bit offset)
    if branch < 128 then (branch, offset+1) else p.symbol tree fuel (offset+1) (branch-128)

def Packet.takeBits (p : Packet) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, acc => (acc, offset)
  | count+1, offset, acc => p.takeBits count (offset+1) (2*acc + p.bit offset)

def Packet.natural (p : Packet) (tree offset : Nat) : Nat × Nat :=
  let (width, next) := p.symbol tree 32 offset 0
  let (value, last) := p.takeBits width next 1
  (value-1, last)

end Original

namespace Updated

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

structure Packet where
  page : Nat → Nat
  opTree : Nat
  oldTree : Nat
  mapTree : Nat
  pathTree : Nat
  keepTree : Nat

def Packet.bit (p : Packet) (offset : Nat) : Nat :=
  if (p.page (offset / 4096)).testBit (4095 - offset % 4096) then 1 else 0

/-- Read a big-endian field. A decoded width is less than 128, so at most two
    successive 4096-bit pages contribute to the result. -/
def Packet.window (p : Packet) (offset width : Nat) : Nat :=
  let pageIndex := offset / 4096
  let remaining := 4096 - offset % 4096
  if width ≤ remaining then
    (p.page pageIndex >>> (remaining - width)) % 2^width
  else
    let tailWidth := width - remaining
    ((p.page pageIndex % 2^remaining) <<< tailWidth) +
      (p.page (pageIndex + 1) >>> (4096 - tailWidth))

def Packet.symbol (p : Packet) (tree : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0, offset)
  | fuel+1, offset, node =>
    let branch := digit 8 tree (2*node + p.bit offset)
    if branch < 128 then (branch, offset+1) else p.symbol tree fuel (offset+1) (branch-128)

def Packet.natural (p : Packet) (tree offset : Nat) : Nat × Nat :=
  let (width, next) := p.symbol tree 32 offset 0
  (2^width + p.window next width - 1, next + width)

end Updated

namespace PageWindow

theorem bit_exact (a : Original.Packet) (b : Updated.Packet) (h : ∀ i, b.page i = flip 9 (a.page i))
    (i : Nat) : a.bit i = b.bit i := by
  calc
    a.bit i = originalBit a.page i := by
      simp only [Original.Packet.bit, Original.Packet.byte, Original.digit,
        Nat.one_mul, Nat.pow_one, originalBit]
    _ = (if streamBit b.page i then 1 else 0) := originalBit_flip a.page b.page h i
    _ = b.bit i := rfl

theorem symbol_exact (a : Original.Packet) (b : Updated.Packet) (h : ∀ i, b.page i = flip 9 (a.page i))
    (tree fuel offset node : Nat) : a.symbol tree fuel offset node = b.symbol tree fuel offset node := by
  induction fuel generalizing offset node with
  | zero => rfl
  | succ fuel ih =>
    simp only [Original.Packet.symbol, Updated.Packet.symbol, bit_exact a b h, ih,
      Original.digit, Updated.digit]
    rfl

theorem scalar_take (a : Original.Packet) (b : Updated.Packet) (h : ∀ i, b.page i = flip 9 (a.page i))
    (width offset acc : Nat) :
    a.takeBits width offset acc = takeBits (streamBit b.page) width offset acc := by
  induction width generalizing offset acc with
  | zero => rfl
  | succ w ih =>
    rw [Original.Packet.takeBits, takeBits, bit_exact a b h, ih]
    rfl

private theorem symbol_small (b : Updated.Packet) (tree fuel offset node : Nat) :
    (b.symbol tree fuel offset node).1 < 128 := by
  induction fuel generalizing offset node with
  | zero => exact Nat.zero_lt_succ _
  | succ fuel ih =>
    rw [Updated.Packet.symbol]
    split
    · assumption
    · apply ih

set_option exponentiation.threshold 8192 in
theorem natural_exact (a : Original.Packet) (b : Updated.Packet) (h : ∀ i, b.page i = flip 9 (a.page i))
    (tree offset : Nat) : a.natural tree offset = b.natural tree offset := by
  unfold Original.Packet.natural Updated.Packet.natural
  rw [symbol_exact a b h]
  cases record : b.symbol tree 32 offset 0 with
  | mk width next =>
    have small := symbol_small b tree 32 offset 0
    rw [record] at small
    have short : width ≤ 4096 := by change width < 128 at small; omega
    have bounded (i : Nat) : b.page i < 2^4096 := by
      rw [h i]
      exact flip_bounded 9 _
    simp only [scalar_take a b h, takeBits_window b.page bounded next width 1 short, Nat.mul_one]
    rfl

end PageWindow

#print axioms PageWindow.natural_exact

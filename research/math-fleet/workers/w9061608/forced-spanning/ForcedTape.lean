import ForcedWire

/-! A bitstream decoder for independently recorded spanning graph operations. -/
namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire

structure Tape where
  page : Nat → Nat
  word : Nat → Nat
  slotWidth : Nat
  wordWidth : Nat

def Tape.field (p : Tape) (offset width : Nat) : Nat :=
  let j := offset/2048
  let bit := offset%2048
  let low := p.page j >>> bit
  if bit+width ≤ 2048 then low % (2^width)
  else (low ||| (p.page (j+1) <<< (2048-bit))) % (2^width)

def Tape.storeAt (p : Tape) (_position offset : Nat) : Option Nat :=
  if p.field offset 1 = 0 then none else some (p.field (offset+1) p.slotWidth)

def Tape.read (p : Tape) (offset : Nat) : Event × Nat :=
  let tag := offset+1+(if p.field offset 1 = 0 then 0 else p.slotWidth)
  let head := p.field tag 2
  let x := tag+2
  if head = 0 then
    let slot := p.field x p.slotWidth
    let j := x+p.slotWidth
    if p.field j 1 = 0 then (.reference slot (p.word (p.field (j+1) 1)),j+2)
    else if p.field (j+1) 1 = 0 then (.reference slot (p.word (2+p.field (j+2) 4)),j+6)
    else (.reference slot (p.word (p.field (j+2) p.wordWidth)),j+2+p.wordWidth)
  else if head = 1 then (.step (.mark (p.field x 5)),x+5)
  else if head = 2 then
    let u := p.field (x+1) 5
    (if p.field x 1 = 0 then .step (.short u) else .step (.branch u), x+6)
  else if p.field x 1 = 0 then (.step (.edge (p.field (x+1) 5) (p.field (x+6) 5)),x+11)
  else if p.field (x+1) 1 = 0 then (.step .three,x+2)
  else
    let u := p.field (x+3) 5
    let v := p.field (x+8) 5
    (if p.field (x+2) 1 = 0 then .step (.adjacent u v) else .step (.high u v),x+13)

def Tape.run (p : Tape) (n fuel : Nat) (root : PackedBoard) : Option (SlotMemo.State PackedBoard) :=
  (machine n p.slotWidth p.storeAt p.read).visit fuel root ⟨0,0,.empty⟩

theorem Tape.excludes (p : Tape) (n fuel : Nat) (root : PackedBoard)
    (checked : (p.run n fuel root).isSome = true) : Excluded n root := by
  cases h : p.run n fuel root with
  | none => rw [h] at checked; cases checked
  | some out => exact completed n p.slotWidth p.storeAt p.read fuel root out h

private def threeMarks : PackedBoard := ⟨21,0,7⟩
private def sample : Tape := ⟨fun _ => 14,fun _ => 0,1,1⟩

theorem three_marks_check : Excluded 21 threeMarks :=
  sample.excludes 21 1 threeMarks (by decide +kernel)

end W402.LongestPath.Fixed.LocalCertificate.ForcedWire

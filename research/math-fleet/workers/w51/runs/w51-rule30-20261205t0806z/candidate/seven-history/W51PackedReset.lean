import W51PotentialPlanes
import W51SevenHistory

/-! A block of 32,768 assignments shares its seven-bit delay pattern and
its seven exterior high bits. The middle fifteen bits vary in parallel. -/

namespace W51.PackedReset
open W51.SevenHistory W51.BitParallel W51.PotentialPlanes

def word (pattern block index : Nat) : Nat :=
  pattern+128*index+4194304*block

def seed (pattern block bit : Nat) : Nat :=
  if bit<7 then if pattern.testBit bit then mask 15 else 0
  else if bit<22 then W51.BitParallel.inputPlane 15 (bit-7)
  else if block.testBit (bit-22) then mask 15 else 0

def plane (pattern block : Nat) : Nat → Nat → Nat
  | 0,bit => seed pattern block bit
  | time+1,0 => mask 15 ^^^
      (plane pattern block time 0 ||| plane pattern block time 1)
  | time+1,bit+1 => plane pattern block time bit ^^^
      (plane pattern block time (bit+1) ||| plane pattern block time (bit+2))

theorem seed_value (pattern block index bit : Nat) (low : pattern<128)
    (inside : index<32768) : (seed pattern block bit).testBit index=
      (word pattern block index).testBit bit := by
  have lowPartBound : pattern+128*index<2^22 := by omega
  have splitHigh := Nat.testBit_two_pow_mul_add block lowPartBound bit
  have splitLow := Nat.testBit_two_pow_mul_add index (show pattern<2^7 by exact low) bit
  have rearrange : word pattern block index=2^22*block+(pattern+128*index) := by
    unfold word
    omega
  rw [rearrange,splitHigh]
  by_cases first : bit<7
  · have early : bit<22 := by omega
    rw [if_pos early,show pattern+128*index=2^7*index+pattern by omega,splitLow,if_pos first]
    unfold seed
    rw [if_pos first]
    cases h : pattern.testBit bit
    · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit]
    · simp only [if_true,mask_value 15 index inside]
  · by_cases middle : bit<22
    · rw [if_pos middle,show pattern+128*index=2^7*index+pattern by omega,splitLow,if_neg first]
      simp only [seed,if_neg first,if_pos middle,variable_value 15 (bit-7) index inside]
    · rw [if_neg middle]
      unfold seed
      rw [if_neg first,if_neg middle]
      cases h : block.testBit (bit-22)
      · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit]
      · simp only [if_true,mask_value 15 index inside]

private theorem blackInput : ∀ time : Fin 9, (511 : Nat).testBit time.val=true := by
  decide +kernel

theorem plane_value (pattern block index : Nat) (low : pattern<128) (inside : index<32768)
    (time bit : Nat) (early : time≤9) :
    (plane pattern block time bit).testBit index=
      (east 511 (word pattern block index) time).testBit bit := by
  induction time generalizing bit with
  | zero => exact seed_value pattern block index bit low inside
  | succ time ih =>
    let x := east 511 (word pattern block index) time
    have driver := blackInput ⟨time,by omega⟩
    cases bit with
    | zero =>
      change (mask 15 ^^^ (plane pattern block time 0 ||| plane pattern block time 1)).testBit index=
        ((2*x+((511 : Nat).testBit time).toNat) ^^^ (x ||| (x >>> 1))).testBit 0
      have bit : (2*x+((511 : Nat).testBit time).toNat).testBit 0=true := by
        rw [driver,Nat.testBit_zero]
        change decide ((2*x+1)%2=1)=true
        exact decide_eq_true (by omega)
      rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
        Nat.testBit_shiftRight,mask_value 15 index inside,bit,ih 0 (by omega),ih 1 (by omega)]
    | succ bit =>
      change (plane pattern block time bit ^^^
          (plane pattern block time (bit+1) ||| plane pattern block time (bit+2))).testBit index=
        ((2*x+((511 : Nat).testBit time).toNat) ^^^ (x ||| (x >>> 1))).testBit (bit+1)
      have left : (2*x+((511 : Nat).testBit time).toNat).testBit (bit+1)=x.testBit bit := by
        rw [driver,Nat.testBit_succ]
        change ((2*x+1)/2).testBit bit=x.testBit bit
        rw [show (2*x+1)/2=x by omega]
      rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
        Nat.testBit_shiftRight,left,show 1+(bit+1)=bit+2 by omega,
        ih bit (by omega),ih (bit+1) (by omega),ih (bit+2) (by omega)]

#print axioms word
#print axioms seed
#print axioms plane
#print axioms seed_value
#print axioms plane_value
end W51.PackedReset

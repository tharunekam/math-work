import Init

/-! The first zero subtree reads bits 2060 through 3684 in the 47-branch
certificate. These bits lie within its first 512-byte word. The decoder below
is copied from the W114 certificate; the expected tags are independently
reconstructed from the canonical Huffman counts. -/

namespace MathFleet.W406.FirstCut
structure Book where
  counts : List Nat
  symbols : Array Nat

inductive Bytes where
  | word (value : Nat)
  | branch (even odd : Bytes)

private def getWord : Bytes → Nat → Nat
  | .word n, i => if i=0 then n else 0
  | .branch left right, i =>
    if i%2=0 then getWord left (i/2) else getWord right (i/2)

private def packetByte (s : Bytes) (offset : Nat) : Nat :=
  Nat.land (Nat.shiftRight (getWord s (offset/512)) (8*(offset%512))) 255

private def readSymbol (s : Bytes) (book : Book) (p : Nat) : Nat × Nat :=
  go book.counts p 0 0 0 (packetByte s (p/8)) (8-p%8)
where
  go : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
    | [], bit, _, _, _, _, _ => (0,bit)
    | count::rest, bit, priorCode, first, start, value, remaining =>
      let (bits,left) := if remaining=0 then (packetByte s (bit/8),8) else (value,remaining)
      let shift := left-1
      let code := 2*priorCode + Nat.land (Nat.shiftRight bits shift) 1
      if first ≤ code && code < first+count then
        ((book.symbols[start+code-first]?).getD 0,bit+1)
      else go rest (bit+1) code (2*(first+count)) (start+count) bits shift


def firstWord : Bytes → Nat
  | .word n => n
  | .branch left _ => firstWord left

private theorem getWord_zero (tree : Bytes) : getWord tree 0 = firstWord tree := by
  induction tree <;> simp_all [getWord, firstWord]

theorem packetByte_first (tree : Bytes) (offset : Nat) (h : offset < 512) :
    packetByte tree offset = packetByte (.word (firstWord tree)) offset := by
  simp [packetByte, Nat.div_eq_of_lt h, getWord_zero, firstWord]

private def word : Nat := 0xba753ebfefd77fa836285c67fffe09582a4020424b44a80d6009d617cfa7a2f5fc27eaa1ce9ff3cf3fbf7fff818a65834850b1a522a2a80804c49605a008950ed0597769022f9437016c019688006d59207d6d53146e898a805b8a26ea569c104503bde743c40250d4d8b70471702788adeff777082201cd12a0a86c09a229f2dbdeddbd1451144b22168896256aba106196c8698a4aa001624b8208bb25fb6e932816a0287ae942546d9d324591ef042034dba80002b6906ec1f52e54b7260451996f220a2a108426224a4d2a376e3e3f51108188449026a4311f80d050a1ea5eeaf3fb81ec7f3e642842b1540241d1ba437d29c99fdfe71b08aa58b6de0b15294a650a8aa522a200287a4b44d0b6ee3622604b100b140b69dbbb862012c4120891040b95a87ad3f9add97a8722450194ec1620886e6b0288856e0b4003892255076e20f63edfbd0b44b7dddd0e10c55613a20096858662091189220da4228840d552b60bb4e1b44d55400a8ad6960020b6a572bbe0c44ed09212b17c875aeae513452839c1ba3bdf058a9088fa22a40321402d5427d63bb451a0026dfe0ec9fbfe40844843504b519ab00181a5273d00d4429490294e500922815b02099134922851a513dfcfff7c828658a83fc4e6094a587e4324a8a6d77f7e8ac4fdfcf1faefa140405b589b48e4520275878a9e04a0ffe71660db12e53bfff9e77b7fef

private def book : Book := ⟨[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4], #[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44]⟩

private def symbol := readSymbol (.word word) book

private def readTags : List Nat → Nat → Option Nat
  | [], offset => some offset
  | tag :: rest, offset =>
    let found := symbol offset
    if found.1 = tag then readTags rest found.2 else none

private theorem readTags_append (xs ys : List Nat) (p : Nat) :
    readTags (xs ++ ys) p = (readTags xs p).bind (readTags ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (symbol p).1 = x
    · simpa only [List.cons_append, readTags, if_pos h] using ih (symbol p).2
    · simp [readTags, h]

private theorem join {xs ys : List Nat} {p q r : Nat}
    (left : readTags xs p = some q) (right : readTags ys q = some r) :
    readTags (xs ++ ys) p = some r := by
  rw [readTags_append, left]
  exact right

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def tags0 : List Nat := [4, 6, 7, 4, 4, 2, 4, 2, 3, 3, 3, 3, 0, 0, 3, 0]

private theorem block0 : readTags tags0 2060 = some 2103 := by
  decide +kernel

private def tags1 : List Nat := [0, 0, 5, 8, 9, 8, 12, 2, 2, 4, 0, 4, 7, 4, 0, 0]

private theorem block1 : readTags tags1 2103 = some 2166 := by
  decide +kernel

private def tags2 : List Nat := [6, 6, 4, 4, 0, 3, 3, 0, 0, 3, 0, 0, 0, 2, 4, 3]

private theorem block2 : readTags tags2 2166 = some 2206 := by
  decide +kernel

private def tags3 : List Nat := [0, 4, 2, 3, 3, 0, 0, 2, 3, 3, 0, 0, 5, 3, 0, 0]

private theorem block3 : readTags tags3 2206 = some 2242 := by
  decide +kernel

private def tags4 : List Nat := [8, 21, 0, 2, 0, 0, 11, 8, 9, 3, 0, 4, 6, 6, 4, 3]

private theorem block4 : readTags tags4 2242 = some 2313 := by
  decide +kernel

private def tags5 : List Nat := [3, 0, 0, 4, 3, 0, 0, 5, 2, 0, 2, 0, 0, 0, 0, 8]

private theorem block5 : readTags tags5 2313 = some 2354 := by
  decide +kernel

private def tags6 : List Nat := [5, 0, 5, 2, 2, 0, 2, 5, 2, 2, 0, 3, 0, 3, 0, 2]

private theorem block6 : readTags tags6 2354 = some 2395 := by
  decide +kernel

private def tags7 : List Nat := [3, 0, 3, 0, 0, 0, 2, 3, 0, 0, 3, 3, 0, 3, 0, 10]

private theorem block7 : readTags tags7 2395 = some 2434 := by
  decide +kernel

private def tags8 : List Nat := [8, 5, 6, 0, 5, 6, 3, 3, 3, 0, 2, 5, 4, 0, 4, 0]

private theorem block8 : readTags tags8 2434 = some 2481 := by
  decide +kernel

private def tags9 : List Nat := [3, 0, 3, 0, 3, 0, 5, 2, 0, 2, 0, 3, 0, 0, 0, 4]

private theorem block9 : readTags tags9 2481 = some 2517 := by
  decide +kernel

private def tags10 : List Nat := [3, 0, 0, 3, 3, 0, 3, 0, 3, 0, 5, 8, 5, 3, 3, 3]

private theorem block10 : readTags tags10 2517 = some 2556 := by
  decide +kernel

private def tags11 : List Nat := [0, 3, 0, 0, 3, 0, 0, 2, 5, 4, 4, 5, 4, 3, 0, 0]

private theorem block11 : readTags tags11 2556 = some 2594 := by
  decide +kernel

private def tags12 : List Nat := [4, 5, 7, 4, 5, 0, 0, 4, 4, 5, 2, 2, 0, 4, 4, 2]

private theorem block12 : readTags tags12 2594 = some 2641 := by
  decide +kernel

private def tags13 : List Nat := [0, 0, 3, 0, 0, 0, 0, 3, 3, 3, 0, 3, 4, 4, 2, 5]

private theorem block13 : readTags tags13 2641 = some 2677 := by
  decide +kernel

private def tags14 : List Nat := [2, 0, 2, 0, 0, 0, 0, 2, 6, 8, 2, 3, 3, 0, 3, 3]

private theorem block14 : readTags tags14 2677 = some 2720 := by
  decide +kernel

private def tags15 : List Nat := [0, 5, 3, 3, 0, 6, 4, 4, 4, 3, 3, 3, 0, 3, 0, 0]

private theorem block15 : readTags tags15 2720 = some 2758 := by
  decide +kernel

private def tags16 : List Nat := [4, 5, 2, 4, 6, 2, 3, 3, 0, 3, 3, 0, 0, 0, 0, 4]

private theorem block16 : readTags tags16 2758 = some 2798 := by
  decide +kernel

private def tags17 : List Nat := [2, 3, 3, 0, 3, 0, 2, 5, 5, 6, 9, 2, 2, 4, 4, 5]

private theorem block17 : readTags tags17 2798 = some 2846 := by
  decide +kernel

private def tags18 : List Nat := [5, 0, 3, 0, 3, 0, 0, 3, 0, 2, 4, 4, 2, 3, 0, 0]

private theorem block18 : readTags tags18 2846 = some 2883 := by
  decide +kernel

private def tags19 : List Nat := [0, 0, 5, 2, 0, 0, 2, 4, 3, 0, 3, 3, 0, 5, 2, 6]

private theorem block19 : readTags tags19 2883 = some 2923 := by
  decide +kernel

private def tags20 : List Nat := [3, 0, 3, 0, 4, 2, 5, 0, 3, 0, 3, 0, 0, 4, 5, 2]

private theorem block20 : readTags tags20 2923 = some 2961 := by
  decide +kernel

private def tags21 : List Nat := [5, 4, 0, 3, 0, 4, 2, 4, 4, 0, 3, 0, 0, 0, 4, 2]

private theorem block21 : readTags tags21 2961 = some 3001 := by
  decide +kernel

private def tags22 : List Nat := [3, 0, 3, 0, 2, 4, 2, 3, 3, 0, 3, 3, 0, 3, 0, 3]

private theorem block22 : readTags tags22 3001 = some 3036 := by
  decide +kernel

private def tags23 : List Nat := [3, 0, 4, 6, 6, 6, 6, 7, 5, 5, 10, 2, 3, 3, 0, 5]

private theorem block23 : readTags tags23 3036 = some 3090 := by
  decide +kernel

private def tags24 : List Nat := [2, 3, 0, 0, 3, 0, 4, 4, 2, 4, 3, 0, 3, 3, 0, 0]

private theorem block24 : readTags tags24 3090 = some 3127 := by
  decide +kernel

private def tags25 : List Nat := [0, 0, 2, 4, 2, 5, 2, 0, 0, 3, 0, 2, 3, 0, 0, 3]

private theorem block25 : readTags tags25 3127 = some 3165 := by
  decide +kernel

private def tags26 : List Nat := [0, 0, 6, 13, 9, 7, 4, 4, 2, 3, 0, 0, 3, 0, 6, 6]

private theorem block26 : readTags tags26 3165 = some 3221 := by
  decide +kernel

private def tags27 : List Nat := [0, 0, 6, 0, 2, 0, 3, 0, 4, 4, 7, 5, 0, 5, 4, 0]

private theorem block27 : readTags tags27 3221 = some 3264 := by
  decide +kernel

private def tags28 : List Nat := [3, 3, 0, 0, 0, 0, 0, 4, 2, 3, 0, 3, 0, 0, 8, 7]

private theorem block28 : readTags tags28 3264 = some 3306 := by
  decide +kernel

private def tags29 : List Nat := [7, 2, 0, 0, 5, 2, 3, 3, 0, 3, 0, 0, 2, 6, 0, 4]

private theorem block29 : readTags tags29 3306 = some 3348 := by
  decide +kernel

private def tags30 : List Nat := [3, 4, 5, 4, 0, 3, 0, 5, 2, 3, 3, 0, 4, 4, 5, 0]

private theorem block30 : readTags tags30 3348 = some 3388 := by
  decide +kernel

private def tags31 : List Nat := [0, 0, 2, 3, 3, 3, 0, 3, 0, 4, 4, 5, 0, 3, 3, 0]

private theorem block31 : readTags tags31 3388 = some 3424 := by
  decide +kernel

private def tags32 : List Nat := [3, 3, 0, 5, 5, 5, 4, 7, 2, 2, 0, 0, 4, 2, 4, 4]

private theorem block32 : readTags tags32 3424 = some 3469 := by
  decide +kernel

private def tags33 : List Nat := [4, 0, 0, 0, 0, 2, 3, 0, 3, 0, 4, 2, 0, 0, 0, 4]

private theorem block33 : readTags tags33 3469 = some 3506 := by
  decide +kernel

private def tags34 : List Nat := [4, 2, 0, 0, 0, 3, 0, 5, 7, 3, 3, 0, 0, 4, 6, 0]

private theorem block34 : readTags tags34 3506 = some 3547 := by
  decide +kernel

private def tags35 : List Nat := [0, 3, 0, 5, 2, 4, 5, 6, 4, 2, 6, 2, 0, 0, 0, 6]

private theorem block35 : readTags tags35 3547 = some 3592 := by
  decide +kernel

private def tags36 : List Nat := [2, 4, 3, 0, 0, 2, 3, 3, 0, 0, 0, 0, 0, 4, 2, 4]

private theorem block36 : readTags tags36 3592 = some 3630 := by
  decide +kernel

private def tags37 : List Nat := [4, 2, 3, 0, 0, 0, 3, 0, 0, 0, 2, 3, 3, 3, 0, 3]

private theorem block37 : readTags tags37 3630 = some 3665 := by
  decide +kernel

private def tags38 : List Nat := [3, 0, 3, 0, 3, 0, 3, 3, 3, 0]

private theorem block38 : readTags tags38 3665 = some 3685 := by
  decide +kernel

def tags : List Nat :=
  tags0 ++ tags1 ++ tags2 ++ tags3 ++ tags4 ++ tags5 ++ tags6 ++ tags7 ++ tags8 ++ tags9 ++ tags10 ++ tags11 ++ tags12 ++ tags13 ++ tags14 ++ tags15 ++ tags16 ++ tags17 ++ tags18 ++ tags19 ++ tags20 ++ tags21 ++ tags22 ++ tags23 ++ tags24 ++ tags25 ++ tags26 ++ tags27 ++ tags28 ++ tags29 ++ tags30 ++ tags31 ++ tags32 ++ tags33 ++ tags34 ++ tags35 ++ tags36 ++ tags37 ++ tags38

theorem tag_count : tags.length = 618 := by decide +kernel

theorem end_cursor : readTags tags 2060 = some 3685 :=
  join block0 (join block1 (join block2 (join block3 (join block4 (join block5 (join block6 (join block7 (join block8 (join block9 (join block10 (join block11 (join block12 (join block13 (join block14 (join block15 (join block16 (join block17 (join block18 (join block19 (join block20 (join block21 (join block22 (join block23 (join block24 (join block25 (join block26 (join block27 (join block28 (join block29 (join block30 (join block31 (join block32 (join block33 (join block34 (join block35 (join block36 (join block37 (block38))))))))))))))))))))))))))))))))))))))

end MathFleet.W406.FirstCut

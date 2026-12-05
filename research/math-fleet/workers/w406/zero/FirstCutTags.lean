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

private def suffix38 := tags38
private theorem finish38 : readTags suffix38 3665 = some 3685 := block38

private def suffix37 := tags37 ++ suffix38
private theorem finish37 : readTags suffix37 3630 = some 3685 :=
  @join tags37 suffix38 3630 3665 3685 block37 finish38

private def suffix36 := tags36 ++ suffix37
private theorem finish36 : readTags suffix36 3592 = some 3685 :=
  @join tags36 suffix37 3592 3630 3685 block36 finish37

private def suffix35 := tags35 ++ suffix36
private theorem finish35 : readTags suffix35 3547 = some 3685 :=
  @join tags35 suffix36 3547 3592 3685 block35 finish36

private def suffix34 := tags34 ++ suffix35
private theorem finish34 : readTags suffix34 3506 = some 3685 :=
  @join tags34 suffix35 3506 3547 3685 block34 finish35

private def suffix33 := tags33 ++ suffix34
private theorem finish33 : readTags suffix33 3469 = some 3685 :=
  @join tags33 suffix34 3469 3506 3685 block33 finish34

private def suffix32 := tags32 ++ suffix33
private theorem finish32 : readTags suffix32 3424 = some 3685 :=
  @join tags32 suffix33 3424 3469 3685 block32 finish33

private def suffix31 := tags31 ++ suffix32
private theorem finish31 : readTags suffix31 3388 = some 3685 :=
  @join tags31 suffix32 3388 3424 3685 block31 finish32

private def suffix30 := tags30 ++ suffix31
private theorem finish30 : readTags suffix30 3348 = some 3685 :=
  @join tags30 suffix31 3348 3388 3685 block30 finish31

private def suffix29 := tags29 ++ suffix30
private theorem finish29 : readTags suffix29 3306 = some 3685 :=
  @join tags29 suffix30 3306 3348 3685 block29 finish30

private def suffix28 := tags28 ++ suffix29
private theorem finish28 : readTags suffix28 3264 = some 3685 :=
  @join tags28 suffix29 3264 3306 3685 block28 finish29

private def suffix27 := tags27 ++ suffix28
private theorem finish27 : readTags suffix27 3221 = some 3685 :=
  @join tags27 suffix28 3221 3264 3685 block27 finish28

private def suffix26 := tags26 ++ suffix27
private theorem finish26 : readTags suffix26 3165 = some 3685 :=
  @join tags26 suffix27 3165 3221 3685 block26 finish27

private def suffix25 := tags25 ++ suffix26
private theorem finish25 : readTags suffix25 3127 = some 3685 :=
  @join tags25 suffix26 3127 3165 3685 block25 finish26

private def suffix24 := tags24 ++ suffix25
private theorem finish24 : readTags suffix24 3090 = some 3685 :=
  @join tags24 suffix25 3090 3127 3685 block24 finish25

private def suffix23 := tags23 ++ suffix24
private theorem finish23 : readTags suffix23 3036 = some 3685 :=
  @join tags23 suffix24 3036 3090 3685 block23 finish24

private def suffix22 := tags22 ++ suffix23
private theorem finish22 : readTags suffix22 3001 = some 3685 :=
  @join tags22 suffix23 3001 3036 3685 block22 finish23

private def suffix21 := tags21 ++ suffix22
private theorem finish21 : readTags suffix21 2961 = some 3685 :=
  @join tags21 suffix22 2961 3001 3685 block21 finish22

private def suffix20 := tags20 ++ suffix21
private theorem finish20 : readTags suffix20 2923 = some 3685 :=
  @join tags20 suffix21 2923 2961 3685 block20 finish21

private def suffix19 := tags19 ++ suffix20
private theorem finish19 : readTags suffix19 2883 = some 3685 :=
  @join tags19 suffix20 2883 2923 3685 block19 finish20

private def suffix18 := tags18 ++ suffix19
private theorem finish18 : readTags suffix18 2846 = some 3685 :=
  @join tags18 suffix19 2846 2883 3685 block18 finish19

private def suffix17 := tags17 ++ suffix18
private theorem finish17 : readTags suffix17 2798 = some 3685 :=
  @join tags17 suffix18 2798 2846 3685 block17 finish18

private def suffix16 := tags16 ++ suffix17
private theorem finish16 : readTags suffix16 2758 = some 3685 :=
  @join tags16 suffix17 2758 2798 3685 block16 finish17

private def suffix15 := tags15 ++ suffix16
private theorem finish15 : readTags suffix15 2720 = some 3685 :=
  @join tags15 suffix16 2720 2758 3685 block15 finish16

private def suffix14 := tags14 ++ suffix15
private theorem finish14 : readTags suffix14 2677 = some 3685 :=
  @join tags14 suffix15 2677 2720 3685 block14 finish15

private def suffix13 := tags13 ++ suffix14
private theorem finish13 : readTags suffix13 2641 = some 3685 :=
  @join tags13 suffix14 2641 2677 3685 block13 finish14

private def suffix12 := tags12 ++ suffix13
private theorem finish12 : readTags suffix12 2594 = some 3685 :=
  @join tags12 suffix13 2594 2641 3685 block12 finish13

private def suffix11 := tags11 ++ suffix12
private theorem finish11 : readTags suffix11 2556 = some 3685 :=
  @join tags11 suffix12 2556 2594 3685 block11 finish12

private def suffix10 := tags10 ++ suffix11
private theorem finish10 : readTags suffix10 2517 = some 3685 :=
  @join tags10 suffix11 2517 2556 3685 block10 finish11

private def suffix9 := tags9 ++ suffix10
private theorem finish9 : readTags suffix9 2481 = some 3685 :=
  @join tags9 suffix10 2481 2517 3685 block9 finish10

private def suffix8 := tags8 ++ suffix9
private theorem finish8 : readTags suffix8 2434 = some 3685 :=
  @join tags8 suffix9 2434 2481 3685 block8 finish9

private def suffix7 := tags7 ++ suffix8
private theorem finish7 : readTags suffix7 2395 = some 3685 :=
  @join tags7 suffix8 2395 2434 3685 block7 finish8

private def suffix6 := tags6 ++ suffix7
private theorem finish6 : readTags suffix6 2354 = some 3685 :=
  @join tags6 suffix7 2354 2395 3685 block6 finish7

private def suffix5 := tags5 ++ suffix6
private theorem finish5 : readTags suffix5 2313 = some 3685 :=
  @join tags5 suffix6 2313 2354 3685 block5 finish6

private def suffix4 := tags4 ++ suffix5
private theorem finish4 : readTags suffix4 2242 = some 3685 :=
  @join tags4 suffix5 2242 2313 3685 block4 finish5

private def suffix3 := tags3 ++ suffix4
private theorem finish3 : readTags suffix3 2206 = some 3685 :=
  @join tags3 suffix4 2206 2242 3685 block3 finish4

private def suffix2 := tags2 ++ suffix3
private theorem finish2 : readTags suffix2 2166 = some 3685 :=
  @join tags2 suffix3 2166 2206 3685 block2 finish3

private def suffix1 := tags1 ++ suffix2
private theorem finish1 : readTags suffix1 2103 = some 3685 :=
  @join tags1 suffix2 2103 2166 3685 block1 finish2

private def suffix0 := tags0 ++ suffix1
private theorem finish0 : readTags suffix0 2060 = some 3685 :=
  @join tags0 suffix1 2060 2103 3685 block0 finish1

def tags : List Nat := suffix0

theorem tag_count : tags.length = 618 := by decide +kernel

theorem end_cursor : readTags tags 2060 = some 3685 := finish0

end MathFleet.W406.FirstCut

import W51SevenHistory

/-! Exact waiting times for the first white-black eastern pair during
nine black driver ticks. The nine-tick bound is published in
Rule30PrizeKit.Rule30BlackRuns. This finite classification supplies a
prerequisite for examining consecutive worst-case delays. -/

namespace W51.BlackPairDelay
open W51.SevenHistory

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def table : Nat := 2532057211249924428745007303538695746464128788785444815046181721198331359663192265011993421871455937333658809871367147987574920924730656609976548116942866

def delay (initial : Nat) : Nat :=
  (table >>> (4*(initial%128)))%16

def initialWord (s : Nat → Int → Bool) (A : Nat) (c : Int) : Nat :=
  pack (fun j => s A (c+((j+1 : Nat) : Int))) 11 0

private theorem finite_bound : ∀ initial : Fin 128, delay initial.val≤9 := by decide +kernel

private theorem finite_worst : ∀ initial : Fin 128,
    delay initial.val=9 ↔ initial.val=19 ∨ initial.val=37 ∨ initial.val=51 ∨
      initial.val=69 ∨ initial.val=83 ∨ initial.val=101 ∨ initial.val=115 := by decide +kernel

theorem delay_le (initial : Nat) : delay initial≤9 := by
  simpa only [delay,Nat.mod_mod] using
    finite_bound ⟨initial%128,Nat.mod_lt _ (by decide)⟩

theorem delay_mod (initial : Nat) : delay initial=delay (initial%128) := by
  simp only [delay,Nat.mod_mod]

theorem worst (initial : Nat) :
    delay initial=9 ↔ initial%128=19 ∨ initial%128=37 ∨ initial%128=51 ∨
      initial%128=69 ∨ initial%128=83 ∨ initial%128=101 ∨ initial%128=115 := by
  simpa only [delay,Nat.mod_mod] using
    finite_worst ⟨initial%128,Nat.mod_lt _ (by decide)⟩

/-- Six initial bits cannot determine this delay table. -/
theorem seven_bits_needed :
    ¬ ∃ f : Nat → Nat, ∀ initial, delay initial=f (initial%64) := by
  rintro ⟨f,hf⟩
  have different : delay 5≠delay 69 := by decide +kernel
  apply different
  rw [hf 5,hf 69]

private theorem driver_first : ∀ b : Bool, ∀ t : Fin 9,
    (if b then 1023 else 511 : Nat).testBit t.val=true := by decide +kernel

private theorem driver_last : ∀ b : Bool,
    (if b then 1023 else 511 : Nat).testBit 9=b := by decide +kernel

private theorem packed_classification : ∀ b : Bool, ∀ initial : Fin 2048, ∀ t : Fin 10,
    ((east (if b then 1023 else 511) initial.val t.val).testBit 0=false ∧
      (east (if b then 1023 else 511) initial.val t.val).testBit 1=true) ↔
        delay initial.val≤t.val := by decide +kernel

/-- The first alternating pair appears at the tabled delay, and stays
formed through the ninth tick. The delay uses only the seven lowest
bits of the encoded initial eastern row. -/
theorem physical_classification (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (black : ∀ h, h<9 → s (A+h) c=true)
    (t : Nat) (early : t≤9) :
    (s (A+t) (c+1)=false ∧ s (A+t) (c+2)=true) ↔
      delay (initialWord s A c)≤t := by
  let observations (j : Nat) := s A (c+((j+1 : Nat) : Int))
  let initial := initialWord s A c
  let b := s (A+9) c
  let word : Nat := if b then 1023 else 511
  have bound : initial<2048 := packed_bound observations 11 0
  have wall (h : Nat) (before : h<10) : word.testBit h=s (A+h) c := by
    by_cases first : h<9
    · exact (driver_first b ⟨h,first⟩).trans (black h first).symm
    · obtain rfl : h=9 := by omega
      exact driver_last b
  have seed (j : Nat) (inside : j≤10) :
      initial.testBit j=s A (c+((j+1 : Nat) : Int)) := by
    simpa only [initial,initialWord,observations,Nat.zero_add] using
      packed_value observations 11 0 j (by omega)
  have left := transfer s update A c 10 word initial wall seed t 0 (by omega)
  have right := transfer s update A c 10 word initial wall seed t 1 (by omega)
  change (east word initial t).testBit 0=s (A+t) (c+1) at left
  change (east word initial t).testBit 1=s (A+t) (c+2) at right
  have result := packed_classification b ⟨initial,bound⟩ ⟨t,by omega⟩
  change ((east word initial t).testBit 0=false ∧ (east word initial t).testBit 1=true) ↔
    delay initial≤t at result
  rw [left,right] at result
  exact result

#print axioms delay
#print axioms initialWord
#print axioms delay_le
#print axioms delay_mod
#print axioms worst
#print axioms seven_bits_needed
#print axioms physical_classification
end W51.BlackPairDelay

import W51PackedCone

/-! A forbidden three-row pattern in arbitrary Rule 30 evolutions.
Eight prescribed pixels on the first row and eight on the middle row
force a hidden middle pixel white. The same middle conditions and four
prescribed pixels on the last row force that hidden pixel black. -/

namespace W51.ForbiddenRelay
open W51.SevenHistory W51.Triangle W51.BitParallel W51.PackedCone

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def seedA (i : Nat) := 359+16*(i%2)+512*(i/2)
private def seedB (i : Nat) := 520+4*(i%2)+32*(i/2)

private theorem initial_code : ∀ w : Fin 2048, (w.val &&& 495)=359 →
    ∃ i : Fin 8, w.val=seedA i.val := by decide +kernel

private theorem middle_code : ∀ w : Fin 1024, (w.val &&& 987)=520 →
    ∃ i : Fin 4, w.val=seedB i.val := by decide +kernel

private theorem middle_top : ∀ i : Fin 4, (seedB i.val >>> 6)%16=8 := by decide +kernel

private theorem white_table : ∀ i : Fin 8,
    (nibble 13 (plane 13 11 (seedA i.val) 9) 8 &&& plane 13 11 (seedA i.val) 9 5)=0 := by
  decide +kernel

private theorem black_table : ∀ i : Fin 4,
    (nibble 10 (plane 10 10 (seedB i.val) 8) 10 &&& (mask 10 ^^^ seed 10 10 (seedB i.val) 11))=0 := by
  decide +kernel

private theorem seed_bounds : (∀ i : Fin 8, seedA i.val<2048) ∧
    (∀ i : Fin 4, seedB i.val<1024) := by decide +kernel

private theorem to_white (i : Fin 8) (hi : Fin 8192) :
    let y := cone (seedA i.val+2048*hi.val) 9
    y%16=8 → y.testBit 5=false := by
  change cone (seedA i.val+2048*hi.val) 9%16=8 → (cone (seedA i.val+2048*hi.val) 9).testBit 5=false
  intro same
  have bit := congrArg (fun z : Nat => z.testBit hi.val) (white_table i)
  have matched := nibble_value 13 _ hi.val _ 8 hi.isLt same
    (plane_value 13 11 (seedA i.val) hi.val (seed_bounds.1 i) hi.isLt 9)
  change (nibble 13 (plane 13 11 (seedA i.val) 9) 8 &&&
    plane 13 11 (seedA i.val) 9 5).testBit hi.val=(0 : Nat).testBit hi.val at bit
  rw [Nat.testBit_and,matched,Bool.true_and,
    plane_value 13 11 (seedA i.val) hi.val (seed_bounds.1 i) hi.isLt 9 5,Nat.zero_testBit] at bit
  exact bit

private theorem to_black (i : Fin 4) (hi : Fin 1024) :
    let w := seedB i.val+1024*hi.val
    cone w 8%16=10 → w.testBit 11=true := by
  change cone (seedB i.val+1024*hi.val) 8%16=10 → (seedB i.val+1024*hi.val).testBit 11=true
  intro same
  have bit := congrArg (fun z : Nat => z.testBit hi.val) (black_table i)
  have matched := nibble_value 10 _ hi.val _ 10 hi.isLt same
    (plane_value 10 10 (seedB i.val) hi.val (seed_bounds.2 i) hi.isLt 8)
  change (nibble 10 (plane 10 10 (seedB i.val) 8) 10 &&&
    (mask 10 ^^^ seed 10 10 (seedB i.val) 11)).testBit hi.val=(0 : Nat).testBit hi.val at bit
  rw [Nat.testBit_and,matched,Bool.true_and,Nat.testBit_xor,mask_value 10 hi.val hi.isLt,
    seed_value 10 10 (seedB i.val) hi.val 11 (seed_bounds.2 i) hi.isLt,Nat.zero_testBit] at bit
  cases value : (seedB i.val + 1024*hi.val).testBit 11 <;> simp_all

private theorem part (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (n offset width : Nat) (room : offset+width≤n) :
    (sample s A x n >>> offset)%2^width=sample s A (x+(offset : Int)) width := by
  simpa only [cone,Nat.add_zero,Nat.zero_add] using
    window s update A x n 0 offset width (by omega)

private theorem beginning (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (n width : Nat) (room : width≤n) :
    sample s A x n%2^width=sample s A x width := by
  simpa only [Nat.shiftRight_zero,Int.natCast_zero,Int.add_zero] using
    part s update A x n 0 width (by omega)

theorem forces_white (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (initial : (sample s A x 11 &&& 495)=359)
    (later : sample s (A+9) (x+9) 4=8) : s (A+9) (x+14)=false := by
  let a := sample s A x 24
  have bound : a<16777216 := sample_bound s A x 24
  have low : a%2048=sample s A x 11 := beginning s update A x 24 11 (by decide)
  obtain ⟨i,eq⟩ := initial_code ⟨a%2048,Nat.mod_lt _ (by decide)⟩
    (by change (a%2048 &&& 495)=359; rwa [low])
  change a%2048=seedA i.val at eq
  have restore : seedA i.val+2048*(a/2048)=a := by omega
  have packed : cone a 9%16=8 :=
    (window s update A x 24 9 0 4 (by decide)).trans later
  have result := to_white i ⟨a/2048,by omega⟩
  change cone (seedA i.val+2048*(a/2048)) 9%16=8 →
    (cone (seedA i.val+2048*(a/2048)) 9).testBit 5=false at result
  rw [restore] at result
  have readout : (cone a 9).testBit 5=s (A+9) (x+14) :=
    read s update A x 24 9 5 (by decide)
  exact readout.symm.trans (result packed)

theorem forces_black (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (initial : (sample s A x 10 &&& 987)=520)
    (later : sample s (A+8) (x+8) 4=10) : s A (x+11)=true := by
  let b := sample s A x 20
  have bound : b<1048576 := sample_bound s A x 20
  have low : b%1024=sample s A x 10 := beginning s update A x 20 10 (by decide)
  obtain ⟨j,eq⟩ := middle_code ⟨b%1024,Nat.mod_lt _ (by decide)⟩
    (by change (b%1024 &&& 987)=520; rwa [low])
  change b%1024=seedB j.val at eq
  have restore : seedB j.val+1024*(b/1024)=b := by omega
  have packed : cone b 8%16=10 :=
    (window s update A x 20 8 0 4 (by decide)).trans later
  have result := to_black j ⟨b/1024,by omega⟩
  change cone (seedB j.val+1024*(b/1024)) 8%16=10 →
    (seedB j.val+1024*(b/1024)).testBit 11=true at result
  rw [restore] at result
  exact (sample_bit s A x 20 11 (by decide)).symm.trans (result packed)

theorem obstruction (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (initial : (sample s A x 11 &&& 495)=359)
    (middle : (sample s (A+9) (x+3) 10 &&& 987)=520) :
    sample s (A+17) (x+11) 4≠10 := by
  intro last
  let w := sample s (A+9) (x+3) 10
  have bound : w<1024 := sample_bound s (A+9) (x+3) 10
  obtain ⟨j,eq⟩ := middle_code ⟨w,bound⟩ middle
  change w=seedB j.val at eq
  have sub := part s update (A+9) (x+3) 10 6 4 (by decide)
  change (w >>> 6)%16=sample s (A+9) ((x+3)+6) 4 at sub
  rw [show (x+3)+6=x+9 by omega,eq] at sub
  have white := forces_white s update A x initial (sub.symm.trans (middle_top j))
  have target : sample s ((A+9)+8) ((x+3)+8) 4=10 := by
    rw [show (A+9)+8=A+17 by omega,show (x+3)+8=x+11 by omega]
    exact last
  have black := forces_black s update (A+9) (x+3) middle target
  rw [show (x+3)+11=x+14 by omega] at black
  have impossible : false=true := white.symm.trans black
  contradiction

#print axioms forces_white
#print axioms forces_black
#print axioms obstruction
end W51.ForbiddenRelay

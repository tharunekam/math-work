import W51Triangle

/-! A forbidden three-row pattern in arbitrary Rule 30 evolutions.
Eight prescribed pixels on the first row and eight on the middle row
force a hidden middle pixel white. The same middle conditions and four
prescribed pixels on the last row force that hidden pixel black. -/

namespace W51.ForbiddenRelay
open W51.SevenHistory W51.Triangle

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def seedA (i : Nat) := 359+16*(i%2)+512*(i/2)
private def seedB (i : Nat) := 520+4*(i%2)+32*(i/2)

private theorem initial_code : ∀ w : Fin 2048, (w.val &&& 495)=359 →
    ∃ i : Fin 8, w.val=seedA i.val := by decide +kernel

private theorem middle_code : ∀ w : Fin 1024, (w.val &&& 987)=520 →
    ∃ i : Fin 4, w.val=seedB i.val := by decide +kernel

private theorem middle_top : ∀ i : Fin 4, (seedB i.val >>> 6)%16=8 := by decide +kernel

private theorem to_white : ∀ i : Fin 8, ∀ hi : Fin 8192,
    let y := cone (seedA i.val+2048*hi.val) 9
    y%16=8 → y.testBit 5=false := by decide +kernel

private theorem to_black : ∀ i : Fin 4, ∀ hi : Fin 1024,
    let w := seedB i.val+1024*hi.val
    cone w 8%16=10 → w.testBit 11=true := by decide +kernel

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

theorem obstruction (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (initial : (sample s A x 11 &&& 495)=359)
    (middle : (sample s (A+9) (x+3) 10 &&& 987)=520) :
    sample s (A+17) (x+11) 4≠10 := by
  intro last
  let a := sample s A x 24
  let b := sample s (A+9) (x+3) 20
  have ha : a<16777216 := sample_bound s A x 24
  have hb : b<1048576 := sample_bound s (A+9) (x+3) 20
  have loA : a%2048=sample s A x 11 := beginning s update A x 24 11 (by decide)
  have loB : b%1024=sample s (A+9) (x+3) 10 := beginning s update (A+9) (x+3) 20 10 (by decide)
  obtain ⟨i,ei⟩ := initial_code ⟨a%2048,Nat.mod_lt _ (by decide)⟩
    (by change (a%2048 &&& 495)=359; rwa [loA])
  obtain ⟨j,ej⟩ := middle_code ⟨b%1024,Nat.mod_lt _ (by decide)⟩
    (by change (b%1024 &&& 987)=520; rwa [loB])
  change a%2048=seedA i.val at ei
  change b%1024=seedB j.val at ej
  have aeq : seedA i.val+2048*(a/2048)=a := by omega
  have beq : seedB j.val+1024*(b/1024)=b := by omega
  have sub := part s update (A+9) (x+3) 10 6 4 (by decide)
  rw [show x+3+((6 : Nat) : Int)=x+9 by omega,←loB,ej] at sub
  have target : sample s (A+9) (x+9) 4=8 := sub.symm.trans (middle_top j)
  have leftWord : cone a 9%16=8 := by
    have h := window s update A x 24 9 0 4 (by decide)
    exact h.trans target
  have rightWord : cone b 8%16=10 := by
    have h := window s update (A+9) (x+3) 20 8 0 4 (by decide)
    rw [show A+9+8=A+17 by omega,show x+3+((8+0 : Nat) : Int)=x+11 by omega] at h
    exact h.trans last
  have white := to_white i ⟨a/2048,by omega⟩
  change cone (seedA i.val+2048*(a/2048)) 9%16=8 →
    (cone (seedA i.val+2048*(a/2048)) 9).testBit 5=false at white
  rw [aeq] at white
  have black := to_black j ⟨b/1024,by omega⟩
  change cone (seedB j.val+1024*(b/1024)) 8%16=10 →
    (seedB j.val+1024*(b/1024)).testBit 11=true at black
  rw [beq] at black
  have onLeft : (cone a 9).testBit 5=s (A+9) (x+14) :=
    read s update A x 24 9 5 (by decide)
  have onRight := sample_bit s (A+9) (x+3) 20 11 (by decide)
  rw [show x+3+((11 : Nat) : Int)=x+14 by omega] at onRight
  have impossible : false=true :=
    (white leftWord).symm.trans (onLeft.trans (onRight.symm.trans (black rightWord)))
  contradiction

#print axioms obstruction
end W51.ForbiddenRelay

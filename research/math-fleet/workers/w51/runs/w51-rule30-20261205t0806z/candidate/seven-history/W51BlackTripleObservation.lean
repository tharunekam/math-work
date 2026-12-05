import W51SevenHistory

/-! Two and three consecutive black driver readings admit short Boolean
formulas for the next eastern cell. The three-reading case identifies a
specific four-cell precursor of the last nine-reading center observation. -/

namespace W51.BlackTripleObservation
open W51.SevenHistory

private theorem two_table : ∀ x : Fin 8, (east 3 x.val 2).testBit 0=
    (x.val.testBit 0 && (x.val.testBit 1 || x.val.testBit 2)) := by decide +kernel

private theorem three_table : ∀ x : Fin 16, (east 7 x.val 3).testBit 0=
    ((!(x.val.testBit 0)) && (!(x.val.testBit 1)) && (x.val.testBit 2 || x.val.testBit 3)) := by decide +kernel

private theorem snapshot (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (n w : Nat) (wall : ∀ j, j<n → w.testBit j=s (A+j) c) :
    ∃ x : Fin (2^(n+1)), (∀ j, j≤n → x.val.testBit j=s A (c+((j+1 : Nat) : Int))) ∧
      (east w x.val n).testBit 0=s (A+n) (c+1) := by
  let f (j : Nat) := s A (c+((j+1 : Nat) : Int))
  let x := pack f (n+1) 0
  have copy (j : Nat) (hj : j≤n) : x.testBit j=f j := by
    simpa only [Nat.zero_add] using packed_value f (n+1) 0 j (by omega)
  exact ⟨⟨x,packed_bound f (n+1) 0⟩,copy,transfer s update A c n w x wall copy n 0 (by omega)⟩

theorem two_black (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ j, j<2 → s (A+j) c=true) : s (A+2) (c+1)=
    (s A (c+1) && (s A (c+2) || s A (c+3))) := by
  have ones : ∀ j : Fin 2, (3 : Nat).testBit j.val=true := by decide +kernel
  obtain ⟨x,copy,end_⟩ := snapshot s update A c 2 3 (fun j hj => (ones ⟨j,hj⟩).trans (black j hj).symm)
  have out := two_table x
  rw [copy 0 (by decide),copy 1 (by decide),copy 2 (by decide)] at out
  exact end_.symm.trans out

theorem three_black (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ j, j<3 → s (A+j) c=true) : s (A+3) (c+1)=
    ((!(s A (c+1))) && (!(s A (c+2))) && (s A (c+3) || s A (c+4))) := by
  have ones : ∀ j : Fin 3, (7 : Nat).testBit j.val=true := by decide +kernel
  obtain ⟨x,copy,end_⟩ := snapshot s update A c 3 7 (fun j hj => (ones ⟨j,hj⟩).trans (black j hj).symm)
  have out := three_table x
  rw [copy 0 (by decide),copy 1 (by decide),copy 2 (by decide),copy 3 (by decide)] at out
  exact end_.symm.trans out

/-- On each parity of a black driver run the eastern cell remains black
exactly while every two-step factor is open. -/
theorem even_run (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int) (k : Nat)
    (black : ∀ j, j<2*k → s (A+j) c=true) :
    s (A+2*k) (c+1)=true ↔ s A (c+1)=true ∧
      ∀ j, j<k → s (A+2*j) (c+2)=true ∨ s (A+2*j) (c+3)=true := by
  induction k with
  | zero => simp
  | succ k ih =>
    have old := ih (fun j hj => black j (by omega))
    have last := two_black s update (A+2*k) c (fun j hj => by
      rw [show A+2*k+j=A+(2*k+j) by omega]
      exact black (2*k+j) (by omega))
    rw [show A+2*(k+1)=A+2*k+2 by omega,last,Bool.and_eq_true,Bool.or_eq_true,old]
    constructor
    · rintro ⟨⟨start,earlier⟩,final_⟩
      refine ⟨start,fun j hj => ?_⟩
      by_cases early : j<k
      · exact earlier j early
      · obtain rfl : j=k := by omega
        exact final_
    · rintro ⟨start,all_⟩
      exact ⟨⟨start,fun j hj => all_ j (by omega)⟩,all_ k (by omega)⟩

/-- The chronological word 000000111 has eastern black exactly when the
first two eastern cells were white and cells three and four were not both
white at the first black tick. -/
theorem rare_word (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (word : ∀ j, j<9 → s (A+j) c=(448 : Nat).testBit j) :
    s (A+9) (c+1)=true ↔ s (A+6) (c+1)=false ∧ s (A+6) (c+2)=false ∧
      (s (A+6) (c+3)=true ∨ s (A+6) (c+4)=true) := by
  have bits : ∀ j : Fin 3, (448 : Nat).testBit (6+j.val)=true := by decide +kernel
  have b (j : Nat) (hj : j<3) : s (A+6+j) c=true := by
    rw [show A+6+j=A+(6+j) by omega,word (6+j) (by omega)]
    exact bits ⟨j,hj⟩
  have step := three_black s update (A+6) c b
  change s (A+9) (c+1)=_ at step
  rw [step]
  cases s (A+6) (c+1) <;> cases s (A+6) (c+2) <;> cases s (A+6) (c+3) <;> cases s (A+6) (c+4) <;> decide

#print axioms two_black
#print axioms three_black
#print axioms even_run
#print axioms rare_word
end W51.BlackTripleObservation

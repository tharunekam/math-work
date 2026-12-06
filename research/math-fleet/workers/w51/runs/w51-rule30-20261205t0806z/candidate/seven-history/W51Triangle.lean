import W51SevenHistory

/-! Encode a row from west to east. Advancing the origin one site east
at every tick removes the unknown exterior from the west and gives a
finite triangular evaluation. -/

namespace W51.Triangle
open W51.SevenHistory

def sample (s : Nat → Int → Bool) (A : Nat) (x : Int) (n : Nat) : Nat :=
  pack (fun j => s A (x+(j : Int))) n 0

def cone (word : Nat) : Nat → Nat
  | 0 => word
  | t+1 =>
    let y := cone word t
    y ^^^ ((y >>> 1) ||| (y >>> 2))

theorem sample_bound (s : Nat → Int → Bool) (A : Nat) (x : Int) (n : Nat) :
    sample s A x n<2^n := packed_bound _ n 0

theorem sample_bit (s : Nat → Int → Bool) (A : Nat) (x : Int) (n j : Nat) (hj : j<n) :
    (sample s A x n).testBit j=s A (x+(j : Int)) := by
  simpa only [sample,Nat.zero_add] using packed_value (fun j => s A (x+(j : Int))) n 0 j hj

theorem read (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (n t j : Nat) (inside : j+2*t<n) :
    (cone (sample s A x n) t).testBit j=s (A+t) (x+((j+t : Nat) : Int)) := by
  induction t generalizing j with
  | zero => simpa only [cone,Nat.add_zero] using sample_bit s A x n j (by omega)
  | succ t ih =>
    rw [cone,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      ih j (by omega),ih (1+j) (by omega),ih (2+j) (by omega),
      show A+(t+1)=(A+t)+1 by omega,update]
    congr 1
    · congr 1 <;> omega
    · congr 1 <;> congr 1 <;> omega

private theorem mod_same (a b width : Nat) (bits : ∀ j, j<width → a.testBit j=b.testBit j) :
    a%2^width=b%2^width := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases valid : j<width
  · simp only [decide_eq_true valid,Bool.true_and]
    exact bits j valid
  · simp only [decide_eq_false valid,Bool.false_and]

theorem window (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (n t offset width : Nat) (inside : offset+width+2*t≤n) :
    ((cone (sample s A x n) t >>> offset)%2^width)=
      sample s (A+t) (x+((t+offset : Nat) : Int)) width := by
  let readout := sample s (A+t) (x+((t+offset : Nat) : Int)) width
  have eq := mod_same (cone (sample s A x n) t >>> offset) readout width (by
    intro j hj
    rw [Nat.testBit_shiftRight,read s update A x n t (offset+j) (by omega)]
    change s (A+t) (x+((offset+j+t : Nat) : Int))=
      (sample s (A+t) (x+((t+offset : Nat) : Int)) width).testBit j
    rw [sample_bit s (A+t) _ width j hj]
    congr 1 <;> omega)
  have bound : readout<2^width := sample_bound s (A+t) _ width
  exact eq.trans (Nat.mod_eq_of_lt bound)

#print axioms sample
#print axioms cone
#print axioms sample_bound
#print axioms sample_bit
#print axioms read
#print axioms window
end W51.Triangle

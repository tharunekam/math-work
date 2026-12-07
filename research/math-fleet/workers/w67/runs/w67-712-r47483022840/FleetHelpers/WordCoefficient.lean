prelude
import FleetHelpers.WordBinomial

namespace FleetHelpers.WordSampling

theorem binom_one (n : Nat) : binom n 1=(n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom,ih]
    simp only [binom,Int.natCast_succ]
    omega

theorem binom_two (n : Nat) :
    2*binom (n+1) 2=(n : Int)*((n : Int)+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [binom,binom_one,Int.mul_add,ih]
    simp only [Int.natCast_succ,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]
    omega

theorem binom_three (n : Nat) :
    6*binom (n+2) 3=(n : Int)*((n : Int)+1)*((n : Int)+2) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have two := binom_two (n+1)
    simp only [Int.natCast_succ] at two
    have twice : 6*binom (n+1+1) 2=3*(((n : Int)+1)*((n : Int)+2)) := by
      calc
        _ = 3*(2*binom (n+1+1) 2) := by omega
        _ = _ := by rw [two]; congr 2 <;> omega
    change 6*binom (n+2+1) 3=_
    rw [binom,Int.mul_add]
    rw [show n+2=n+1+1 by omega,twice]
    rw [show n+1+1=n+2 by omega,ih]
    simp only [Int.natCast_succ]
    rw [show (n : Int)+1+1=(n : Int)+2 by omega,
      show (n : Int)+1+2=(n : Int)+3 by omega]
    calc
      _ = (3+(n : Int))*(((n : Int)+1)*((n : Int)+2)) := by
        rw [Int.mul_assoc (n : Int) ((n : Int)+1) ((n : Int)+2)]
        exact (Int.add_mul 3 (n : Int) (((n : Int)+1)*((n : Int)+2))).symm
      _ = _ := by
        rw [show 3+(n : Int)=(n : Int)+3 by omega]
        simp only [Int.mul_assoc,Int.mul_comm]

theorem coefficient4096 : binom 4096 3=11444858880 := by
  have h := binom_three 4094
  change 6*binom 4096 3=68669153280 at h
  omega

set_option exponentiation.threshold 4096

/-- The finite hereditary ceiling gives an exact bound on independently sampled signed triples
for every alphabet, including rational weights with any common denominator. -/
theorem signed4096 {C : Type} (A : List C) (f : List C → Int)
    (ub : ∀ w, w.length=4096 → subscore 3 f w ≤ 6287530904) :
    11444858880*((A.length^4093 : Nat) : Int)*draw A 3 f ≤
      6287530904*((A.length^4096 : Nat) : Int) := by
  have h := transfer_closed A 4096 3 f 6287530904 (by decide) ub
  rw [coefficient4096] at h
  rw [Int.mul_comm 6287530904 (((A.length^4096 : Nat) : Int))]
  exact h

#print axioms binom_three
#print axioms coefficient4096
#print axioms signed4096
end FleetHelpers.WordSampling

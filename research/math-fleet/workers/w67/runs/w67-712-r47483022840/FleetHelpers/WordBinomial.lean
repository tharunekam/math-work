prelude
import FleetHelpers.WordSampling

namespace FleetHelpers.WordSampling

def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => binom n j + binom n (j+1)

theorem ways_large (m : Int) (n j : Nat) (hj : n<j) : ways m n j=0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [ways,ih j (by omega),ih (j+1) (by omega),Int.mul_zero,Int.add_zero]

theorem binom_large (n j : Nat) (hj : n<j) : binom n j=0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [binom,ih j (by omega),ih (j+1) (by omega),Int.add_zero]

theorem ways_diagonal (m : Int) (n : Nat) : ways m n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ways,ih,ways_large m n (n+1) (by omega),Int.mul_zero,Int.add_zero]

theorem binom_diagonal (n : Nat) : binom n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom,ih,binom_large n (n+1) (by omega),Int.add_zero]

theorem ways_zero (m n : Nat) : ways (m : Int) n 0=((m^n : Nat) : Int) := by
  induction n with
  | zero => simp only [ways,Nat.pow_zero,Int.natCast_one]
  | succ n ih => simp only [ways,ih,Nat.pow_succ,Int.natCast_mul,Int.mul_comm]

/-- The exact number of completions of a chosen j-position subword. -/
theorem ways_closed (m n j : Nat) (hj : j≤n) :
    ways (m : Int) n j=binom n j*((m^(n-j) : Nat) : Int) := by
  induction n generalizing j with
  | zero =>
    have eq : j=0 := by omega
    subst j
    simp only [ways,binom,Nat.sub_self,Nat.pow_zero,Int.natCast_one,Int.one_mul]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [binom,Int.one_mul,Nat.sub_zero]
      exact ways_zero m (n+1)
    | succ j =>
      by_cases eq : j=n
      · subst j
        rw [ways_diagonal,binom_diagonal]
        simp only [Nat.sub_self,Nat.pow_zero,Int.natCast_one,Int.one_mul]
      · have lt : j<n := by omega
        rw [ways,ih j (by omega),ih (j+1) (by omega),binom]
        rw [show n+1-(j+1)=n-j by omega]
        rw [show n-j=(n-(j+1))+1 by omega]
        simp only [Nat.pow_succ,Int.natCast_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm]

theorem transfer_closed {C : Type} (A : List C) (n j : Nat) (f : List C → Int) (B : Int)
    (hj : j≤n) (ub : ∀ w, w.length=n → subscore j f w ≤ B) :
    binom n j*((A.length^(n-j) : Nat) : Int)*draw A j f ≤ ((A.length^n : Nat) : Int)*B := by
  have h := transfer A n j f B ub
  rw [ways_closed _ n j hj,ways_zero] at h
  exact h

/-- The sixteen-point cap transfers to arbitrary rational masses encoded by a finite alphabet.
The draw sum includes every repeated-colour triple. -/
theorem sixteen {C : Type} (A : List C) (f : List C → Int)
    (ub : ∀ w, w.length=16 → subscore 3 f w ≤ 312) :
    560*((A.length^13 : Nat) : Int)*draw A 3 f ≤ 312*((A.length^16 : Nat) : Int) := by
  have h := transfer_closed A 16 3 f 312 (by decide) ub
  rw [show binom 16 3=560 by decide +kernel] at h
  simpa only [Int.mul_comm] using h

#print axioms ways_closed
#print axioms transfer_closed
#print axioms sixteen
end FleetHelpers.WordSampling

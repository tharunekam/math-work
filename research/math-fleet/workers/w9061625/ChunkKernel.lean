import ProofDataCore

namespace PartitionPrimeData

theorem coverEight (test : Nat → Bool) (stop : Nat) {s i : Nat} (pos : 0 < s)
    (h0 : checkBlock test stop s (8*i+0) = true)
    (h1 : checkBlock test stop s (8*i+1) = true)
    (h2 : checkBlock test stop s (8*i+2) = true)
    (h3 : checkBlock test stop s (8*i+3) = true)
    (h4 : checkBlock test stop s (8*i+4) = true)
    (h5 : checkBlock test stop s (8*i+5) = true)
    (h6 : checkBlock test stop s (8*i+6) = true)
    (h7 : checkBlock test stop s (8*i+7) = true) :
    checkBlock test stop (8*s) i = true := by
  apply List.all_eq_true.mpr
  intro j member
  have bound : j < 8*s := List.mem_range.mp member
  have quotient : j/s < 8 := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have cases : j/s = 0 ∨ j/s = 1 ∨ j/s = 2 ∨ j/s = 3 ∨
      j/s = 4 ∨ j/s = 5 ∨ j/s = 6 ∨ j/s = 7 := by
    generalize j/s = k at quotient ⊢
    omega
  have check : checkBlock test stop s (8*i+j/s) = true := by
    rcases cases with x|x|x|x|x|x|x|x <;> rw [x] <;> assumption
  have atRem := List.all_eq_true.mp check (j%s) (List.mem_range.mpr (Nat.mod_lt j pos))
  have index : (8*i+j/s)*s + j%s = i*(8*s)+j := by
    rw [Nat.add_mul,Nat.add_assoc]
    have whole : j/s*s + j%s = j := by
      simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j s
    rw [whole,Nat.mul_comm 8 i,Nat.mul_assoc]
  simpa [index] using atRem

end PartitionPrimeData

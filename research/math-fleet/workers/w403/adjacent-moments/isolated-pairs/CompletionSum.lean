import Init

namespace AdjacentMoments.Completion

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n+n

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem triangular_mono {n l : Nat} (hle : n≤l) : triangular n≤triangular l := by
  induction l with
  | zero => have := Nat.eq_zero_of_le_zero hle;subst n;exact Nat.le_refl _
  | succ l ih =>
    by_cases eq : n=l+1
    · rw [eq];exact Nat.le_refl _
    · have h := ih (show n≤l by omega)
      simp only [triangular];omega

theorem increasing_sum (xs : List Nat) (K : Nat) (ho : xs.Pairwise (·<·))
    (hl : ∀ x∈xs,K≤x) : xs.length*K+triangular xs.length≤xs.sum := by
  induction xs generalizing K with
  | nil => simp [triangular]
  | cons a rest ih =>
    obtain ⟨above,ordered⟩ := List.pairwise_cons.mp ho
    have ha : K≤a := hl a (by simp)
    have h := ih (K+1) ordered (fun x hx=>show K+1≤x by have := above x hx;omega)
    simp only [List.length_cons,List.sum_cons,triangular,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_one] at h
    omega

/-- Smallest possible total exponent sum of any completion to at least m
    distinct marks, given its entire lower prefix and the next eligible index. -/
theorem completion_sum (early late : List Nat) (K m : Nat)
    (ordered : late.Pairwise (·<·)) (high : ∀ x∈late,K≤x)
    (count : m≤early.length+late.length) :
    early.sum+(m-early.length)*K+triangular (m-early.length)≤(early++late).sum := by
  have card : m-early.length≤late.length := by omega
  have mul := Nat.mul_le_mul_right K card
  have tri := triangular_mono card
  have sum := increasing_sum late K ordered high
  rw [List.sum_append]
  omega

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 16384 in
theorem factorial_floor_503 : 2^3794≤factorial 503 ∧ factorial 503<2^3795 := by decide

#print axioms completion_sum
#print axioms factorial_floor_503
end AdjacentMoments.Completion

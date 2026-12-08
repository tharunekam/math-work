import Init

/-! The first odd cofactor at dyadic level 18 has a prime factor whose
predecessor has two-adic valuation exactly 19. The list theorem only
needs the usual multiplicative-order congruence for its factors. -/
namespace Level18ExactOrder

def oddCofactor : Nat := (53^(2^18)+1)/2

private def squared (a m : Nat) : Nat → Nat
  | 0 => a % m
  | k+1 => let v := squared a m k; v*v % m

private theorem squared_correct (a m k : Nat) : squared a m k = a^(2^k) % m := by
  induction k with
  | zero => simp [squared]
  | succ k ih =>
    simp only [squared, ih, Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

private theorem reduce_before_division (a m k : Nat) :
    (a^(2^k)+1)/2 % m = ((squared a (m*2) k + 1) % (m*2))/2 := by
  rw [squared_correct, Nat.mod_add_mod, Nat.mod_mul_left_div_self]

/-- Reduce the power modulo 2^21 before dividing by two. -/
theorem cofactor_residue : oddCofactor % 1048576 = 524289 := by
  unfold oddCofactor
  have small : ((squared 53 (1048576*2) 18 + 1) % (1048576*2))/2 = 524289 := by decide +kernel
  exact Eq.trans (reduce_before_division 53 1048576 18) small

private theorem product_one (xs : List Nat)
    (allOne : ∀ x ∈ xs, x % 1048576 = 1) : xs.prod % 1048576 = 1 := by
  induction xs with
  | nil => decide
  | cons p tail ih =>
    rw [List.prod_cons, Nat.mul_mod, allOne p (List.mem_cons_self ..),
      ih (fun x hx => allOne x (List.mem_cons_of_mem p hx))]

private theorem only_low_residue (p : Nat) (lo : p % 524288 = 1)
    (missing : p % 1048576 ≠ 524289) : p % 1048576 = 1 := by
  have small : p % 1048576 < 1048576 := Nat.mod_lt _ (by decide)
  have congr : p % 1048576 % 524288 = 1 :=
    (Nat.mod_mod_of_dvd p (by decide : 524288 ∣ 1048576)).trans lo
  omega

/-- For any factorization into numbers congruent to one modulo 2^19,
at least one factor is 1+2^19 modulo 2^20. Applying this to the odd
prime factors singles out a seed even without factoring the cofactor. -/
theorem exact_residue_factor (xs : List Nat) (factorization : xs.prod = oddCofactor)
    (orderBound : ∀ p ∈ xs, p % 524288 = 1) :
    ∃ p ∈ xs, p % 1048576 = 524289 := by
  apply Classical.byContradiction
  intro none
  have allOne : ∀ p ∈ xs, p % 1048576 = 1 := by
    intro p hp
    exact only_low_residue p (orderBound p hp) (fun eqn => none ⟨p,hp,eqn⟩)
  have reduced := congrArg (fun n : Nat => n % 1048576) factorization
  have impossible : (1 : Nat) = 524289 :=
    (product_one xs allOne).symm.trans (reduced.trans cofactor_residue)
  exact (by decide : (1 : Nat) ≠ 524289) impossible

end Level18ExactOrder

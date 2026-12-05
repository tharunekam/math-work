import Init

namespace A087597.DigitalCancellation

theorem quotient_digit (x i : Nat) :
    ((x / 8) / 10 ^ i) % 10 =
      (((x / 10 ^ i) % 10000) / 8) % 10 := by
  have h₁ : (x / 8) / 10^i = (x / 10^i) / 8 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 8]
  have h₂ : (8 * 10 : Nat) ∣ 10000 := ⟨125, rfl⟩
  rw [h₁]
  exact (Nat.mod_mul_right_div_self (x / 10^i) 8 10).symm.trans
    ((congrArg (fun z : Nat => z / 8) (Nat.mod_mod_of_dvd (x / 10^i) h₂).symm).trans
      (Nat.mod_mul_right_div_self ((x / 10^i) % 10000) 8 10))

/-- The odd squares used in the exponential sum have triangular quotients. -/
theorem odd_square_div_eight (n : Nat) :
    ((2*n+1)*(2*n+1)) / 8 = n*(n+1)/2 := by
  have h : (2*n+1)*(2*n+1) = 4*(n*(n+1)) + 1 := by
    rw [show 2*n=n+n by omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  rw [h]
  omega

def gap (a b : Nat) : Nat := (Int.ofNat a - Int.ofNat b).natAbs

/-- A zero past the top supplies the last edge. -/
def edges : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: tail => gap a b + 10 * edges (b :: tail)

/-- Replacing two adjacent zeroes by 01, 10, or 11 gives a mixed
difference of magnitude two at the corresponding decimal place.
The boundary digits and every digit outside the pair are arbitrary. -/
theorem mixed_edges (low high : List Nat) :
    edges (low ++ [0, 1] ++ high) + edges (low ++ [1, 0] ++ high) =
      edges (low ++ [0, 0] ++ high) + edges (low ++ [1, 1] ++ high) +
        2 * 10 ^ low.length := by
  induction low with
  | nil =>
    cases high with
    | nil => decide
    | cons b tail =>
      simp only [List.nil_append, List.cons_append, edges, List.length_nil, Nat.pow_zero]
      have h01 : gap 0 1 = 1 := by decide
      have h10 : gap 1 0 = 1 := by decide
      have h00 : gap 0 0 = 0 := by decide
      have h11 : gap 1 1 = 0 := by decide
      omega
  | cons a low ih =>
    cases low with
    | nil =>
      simp only [List.nil_append, List.cons_append, 
        List.length_cons, List.length_nil] at ih ⊢
      change gap a 0 + 10 * edges ([0,1] ++ high) +
          (gap a 1 + 10 * edges ([1,0] ++ high)) =
        gap a 0 + 10 * edges ([0,0] ++ high) +
          (gap a 1 + 10 * edges ([1,1] ++ high)) + 2 * 10 ^ (0+1)
      simp only [List.cons_append, List.nil_append] at *
      omega
    | cons b tail =>
      simp only [List.cons_append, List.length_cons, Nat.pow_succ] at ih ⊢
      change gap a b + 10 * edges ((b :: tail) ++ [0,1] ++ high) +
          (gap a b + 10 * edges ((b :: tail) ++ [1,0] ++ high)) =
        gap a b + 10 * edges ((b :: tail) ++ [0,0] ++ high) +
          (gap a b + 10 * edges ((b :: tail) ++ [1,1] ++ high)) +
          2 * (10 ^ (b :: tail).length * 10)
      simp only [List.cons_append, List.length_cons, Nat.pow_succ] at *
      omega


#print axioms quotient_digit
#print axioms odd_square_div_eight
#print axioms mixed_edges

end A087597.DigitalCancellation

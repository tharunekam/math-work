import DyadicWheel

/-! A sharper reciprocal budget for the blocks with power-of-two exponents. -/

namespace Fleet687.DyadicWheel

open Finset Nat

private theorem interval_mass_self (z : ℕ) : mass z z = 0 := by
  have empty : tail z z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p member
    obtain ⟨prime, large⟩ := mem_filter.mp member
    exact (not_lt_of_ge (mem_primesLE.mp prime).1) large
  rw [mass, empty, sum_empty]

private theorem interval_mass_add {z a b : ℕ} (za : z ≤ a) (ab : a ≤ b) :
    mass z b = mass z a + mass a b := by
  have split : tail z b = tail z a ∪ tail a b := by
    ext p
    by_cases prime : p.Prime
    · simp only [tail, mem_filter, mem_primesLE, mem_union, prime, and_true]
      omega
    · simp only [tail, mem_filter, mem_primesLE, mem_union, prime,
        and_false, false_and, or_false]
  have dis : Disjoint (tail z a) (tail a b) := by
    refine disjoint_left.mpr ?_
    intro p left right
    have low := (mem_primesLE.mp (mem_filter.mp left).1).1
    exact (not_lt_of_ge low) (mem_filter.mp right).2
  unfold mass
  rw [split, sum_union dis]

/-- A consecutive set of dyadic shells has a uniform reciprocal budget. -/
theorem consecutive_shell_mass (a k : ℕ) (positive : 0 < a) :
    mass (2^a) (2^(a+k)) ≤ (k : ℝ) * (2 / (a : ℝ)) := by
  have ap : 0 < (a : ℝ) := by exact_mod_cast positive
  have one (i : ℕ) : mass (2^(a+i)) (2^(a+i+1)) ≤ 2 / (a : ℝ) := by
    apply (shell_mass (a+i) (by omega)).trans
    apply div_le_div_of_nonneg_left (by norm_num) ap
    exact_mod_cast (Nat.le_add_right a i)
  induction k with
  | zero => simp [interval_mass_self]
  | succ k ih =>
    have low : (2 : ℕ)^a ≤ 2^(a+k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have high : (2 : ℕ)^(a+k) ≤ 2^(a+k+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show a+(k+1)=a+k+1 by omega, interval_mass_add low high]
    calc
      _ ≤ (k : ℝ) * (2 / (a : ℝ)) + 2 / (a : ℝ) :=
        add_le_add ih (one k)
      _ = _ := by push_cast; ring

private theorem eight_shell_groups (b : ℕ) (positive : 0 < b) :
    mass (2^(8*b)) (2^(16*b)) ≤ 3/2 := by
  have br : 0 < (b : ℝ) := by exact_mod_cast positive
  have group (j : ℕ) (hj : 0 < j) :
      mass (2^(j*b)) (2^((j+1)*b)) ≤ 2 / (j : ℝ) := by
    have jr : 0 < (j : ℝ) := by exact_mod_cast hj
    rw [show (j+1)*b=j*b+b by ring]
    calc
      _ ≤ (b : ℝ) * (2 / ((j*b : ℕ) : ℝ)) :=
        consecutive_shell_mass (j*b) b (Nat.mul_pos hj positive)
      _ = 2 / (j : ℝ) := by
        push_cast
        field_simp [jr.ne', br.ne']
  have total (t : ℕ) :
      mass (2^(8*b)) (2^((8+t)*b)) ≤
        ∑ j ∈ range t, 2 / ((8+j : ℕ) : ℝ) := by
    induction t with
    | zero => simp [interval_mass_self]
    | succ t ih =>
      have low : (2 : ℕ)^(8*b) ≤ 2^((8+t)*b) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
      have high : (2 : ℕ)^((8+t)*b) ≤ 2^(((8+t)+1)*b) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
      rw [show (8+(t+1))*b=((8+t)+1)*b from
          congrArg (fun u : ℕ => u*b) (Nat.add_assoc 8 t 1).symm,
        interval_mass_add low high, sum_range_succ]
      exact add_le_add ih (group (8+t) (by omega))
  have exact_sum := total 8
  norm_num [sum_range_succ] at exact_sum
  exact exact_sum.trans (by norm_num)

/-- Every sieve block with endpoints 2^(2^r) and 2^(2^(r+1))
has reciprocal prime mass at most three halves. -/
theorem power_two_block_mass (r : ℕ) :
    mass (2^(2^r)) (2^(2*(2^r))) ≤ 3/2 := by
  by_cases small : r < 3
  · interval_cases r
    · change mass 2 4 ≤ 3/2
      have bound := mass_le_card_div (z := 2) (x := 4) (by decide)
      have card : (tail 2 4).card = 1 := by decide
      norm_num [card] at bound
      linarith
    · change mass 4 16 ≤ 3/2
      have bound := mass_le_card_div (z := 4) (x := 16) (by decide)
      have card : (tail 4 16).card = 4 := by decide
      norm_num [card] at bound
      linarith
    · change mass 16 256 ≤ 3/2
      have first := mass_le_card_div (z := 16) (x := 32) (by decide)
      have card : (tail 16 32).card = 5 := by decide
      norm_num [card] at first
      have second := shell_mass 5 (by decide)
      have third := shell_mass 6 (by decide)
      have fourth := shell_mass 7 (by decide)
      norm_num at second third fourth
      have split1 := interval_mass_add (by decide : 16 ≤ 32) (by decide : 32 ≤ 256)
      have split2 := interval_mass_add (by decide : 32 ≤ 64) (by decide : 64 ≤ 256)
      have split3 := interval_mass_add (by decide : 64 ≤ 128) (by decide : 128 ≤ 256)
      linarith
  · let b := 2^(r-3)
    have positive : 0 < b := by dsimp [b]; positivity
    have eight : (2 : ℕ)^r = 8*b := by
      calc
        _ = 2^(3+(r-3)) := congrArg (fun n : ℕ => 2^n) (by omega)
        _ = 2^3*2^(r-3) := pow_add _ _ _
        _ = 8*b := rfl
    rw [eight]
    simpa only [show 2*(8*b)=16*b by omega] using eight_shell_groups b positive

end Fleet687.DyadicWheel

#print axioms Fleet687.DyadicWheel.consecutive_shell_mass
#print axioms Fleet687.DyadicWheel.power_two_block_mass

import Level24SeedArithmetic

namespace FermatProduct

/-- The terms of degree at least two contribute a multiple of the square of
the common modulus. This identity also covers zero modulus and empty lists. -/
theorem product_linear_exact (m : Nat) (js : List Nat) :
    ∃ k : Nat, (js.map (fun j => 1 + m * j)).prod =
      1 + m * js.sum + m ^ 2 * k := by
  induction js with
  | nil => exact ⟨0, by simp⟩
  | cons j js ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + j * js.sum + m * j * k, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hk, Nat.pow_succ,
      Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.add_mul]
    ac_rfl

/-- Reduction modulo the square retains only the linear term. -/
theorem product_mod_square (m : Nat) (js : List Nat) :
    (js.map (fun j => 1 + m * j)).prod % (m ^ 2) =
      (1 + m * js.sum) % (m ^ 2) := by
  obtain ⟨k, hk⟩ := product_linear_exact m js
  rw [hk, Nat.add_mul_mod_self_left]

/-- The sum and the number of odd entries have the same parity. -/
theorem odd_count_mod_two (js : List Nat) :
    (js.filter (fun j => j % 2 == 1)).length % 2 = js.sum % 2 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : j % 2 = 1
    · simp only [List.filter_cons, beq_iff_eq.mpr hj, ↓reduceIte, List.length_cons, List.sum_cons]
      omega
    · have hfalse : (j % 2 == 1) = false := by simp [hj]
      simp only [List.filter_cons, hfalse, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      omega

end FermatProduct

namespace Level24FermatIndices

abbrev stride : Nat := 33554432

/-- The odd half of the level-24 generalized Fermat numerator. -/
def oddHalf (b k : Nat) : Nat := (b ^ (2 ^ k) + 1) / 2

abbrev fermatFactor : Nat := oddHalf 53 24

private theorem certified_residue (b q k r : Nat)
    (hr : Level24SeedArithmetic.squareResidue b q k = r) : b ^ (2 ^ k) % q = r :=
  (Level24SeedArithmetic.squareResidue_eq b q k).symm.trans hr

private theorem half_residue (b k n r v : Nat)
    (hr : Level24SeedArithmetic.squareResidue b (2*n) k = r)
    (hv : ((r + 1) % (2*n)) / 2 = v) : oddHalf b k % n = v := by
  unfold oddHalf
  have h := certified_residue b (2*n) k r hr
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_add_mod _ (2*n) 1, h, hv]

theorem factor_residue : fermatFactor % (stride ^ 2) = 1 + stride * 28989723 := by
  unfold fermatFactor
  exact half_residue 53 24 (stride ^ 2) 1945467378204673 (1 + stride * 28989723)
    (by decide) (by decide)

/-- The sum of the factor indices has a fixed residue modulo the full stride. -/
theorem index_sum {js : List Nat}
    (fac : (js.map (fun j => 1 + stride * j)).prod = fermatFactor) :
    js.sum % stride = 28989723 := by
  have h := FermatProduct.product_mod_square stride js
  rw [fac, factor_residue] at h
  have hd := congrArg (fun x => x / stride) h.symm
  change ((1 + stride * js.sum) % (stride * stride)) / stride =
    (1 + stride * 28989723) / stride at hd
  rw [Nat.mod_mul_right_div_self, Nat.add_mul_div_left 1 js.sum (by decide : 0 < stride),
    Nat.add_mul_div_left 1 28989723 (by decide : 0 < stride)] at hd
  simpa only [show 1 / stride = 0 from by decide, Nat.zero_add] using hd

/-- An odd number of the factor indices carry the first nonzero binary bit. -/
theorem odd_index_count {js : List Nat}
    (fac : (js.map (fun j => 1 + stride * j)).prod = fermatFactor) :
    (js.filter (fun j => j % 2 == 1)).length % 2 = 1 := by
  rw [FermatProduct.odd_count_mod_two]
  calc
    js.sum % 2 = (js.sum % stride) % 2 :=
      (Nat.mod_mod_of_dvd js.sum (by decide : 2 ∣ stride)).symm
    _ = 1 := by rw [index_sum fac] <;> decide

end Level24FermatIndices

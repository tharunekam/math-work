prelude
import FactorRatioBounds

namespace OeisA67599Research

theorem factor_code_append (xs ys : List FactorBlock) (c : Nat) :
    factorCode (xs ++ ys) c = factorCode ys (factorCode xs c) := by
  simp only [factorCode, List.foldl_append]

theorem factor_product_append (xs ys : List FactorBlock) :
    factorProduct (xs ++ ys) = factorProduct xs * factorProduct ys := by
  induction xs with
  | nil => simp only [List.nil_append, factorProduct, List.foldr_nil, Nat.one_mul]
  | cons b xs ih =>
    change b.prime ^ b.exponent * factorProduct (xs ++ ys) =
      (b.prime ^ b.exponent * factorProduct xs) * factorProduct ys
    rw [ih, Nat.mul_assoc]

/-- A valid final block uses at most its entire place-value width. -/
theorem final_block_width_bound (b : FactorBlock) (c : Nat)
    (hp : b.prime < b.primeWidth) (he : b.exponent < b.exponentWidth) :
    (c * b.primeWidth + b.prime) * b.exponentWidth + b.exponent + 1 ≤
      (c + 1) * (b.primeWidth * b.exponentWidth) := by
  have hblock := factor_block_lt_width hp he
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

/-- A prefix with nonincreasing blocks can be estimated separately from its final block. -/
theorem factor_terminal_budget (xs : List FactorBlock) (b : FactorBlock)
    (c F : Nat)
    (hxs : ∀ u, List.Mem u xs →
      u.prime < u.primeWidth ∧ u.exponent < u.exponentWidth ∧
        u.primeWidth * u.exponentWidth ≤ u.prime ^ u.exponent)
    (hp : b.prime < b.primeWidth) (he : b.exponent < b.exponentWidth)
    (hbudget : (c + 1) * (b.primeWidth * b.exponentWidth) ≤ F * b.prime ^ b.exponent) :
    factorCode (xs ++ [b]) c < F * factorProduct (xs ++ [b]) := by
  have htail := factor_tail_bound xs c hxs
  have hblock := final_block_width_bound b (factorCode xs c) hp he
  have hfirst := Nat.mul_le_mul_right (b.primeWidth * b.exponentWidth) htail
  have hsecond := Nat.mul_le_mul_right (factorProduct xs) hbudget
  have hfull : factorCode (xs ++ [b]) c + 1 ≤ F * factorProduct (xs ++ [b]) := by
    calc
      factorCode (xs ++ [b]) c + 1 ≤
          (factorCode xs c + 1) * (b.primeWidth * b.exponentWidth) := by
        simpa only [factor_code_append, factorCode, List.foldl_cons, List.foldl_nil] using hblock
      _ ≤ ((c + 1) * factorProduct xs) * (b.primeWidth * b.exponentWidth) := hfirst
      _ = ((c + 1) * (b.primeWidth * b.exponentWidth)) * factorProduct xs := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (F * b.prime ^ b.exponent) * factorProduct xs := hsecond
      _ = F * factorProduct (xs ++ [b]) := by
        rw [factor_product_append]
        simp only [factorProduct, List.foldr_cons, List.foldr_nil,
          Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

/-- A fixed exponent shift reduces a final-block estimate to one constant inequality. -/
theorem terminal_width_budget {q a P E r K B F : Nat}
    (ha : r ≤ a) (hwidth : E ≤ K * q ^ (a - r))
    (hbase : B * P * K ≤ F * q ^ r) :
    B * (P * E) ≤ F * q ^ a := by
  have hfirst := Nat.mul_le_mul_left (B * P) hwidth
  have hsecond := Nat.mul_le_mul_right (q ^ (a - r)) hbase
  calc
    B * (P * E) ≤ (B * P * K) * q ^ (a - r) := by
      simpa only [Nat.mul_assoc] using hfirst
    _ ≤ (F * q ^ r) * q ^ (a - r) := hsecond
    _ = F * q ^ a := by
      rw [Nat.mul_assoc, ← Nat.pow_add, show r + (a - r) = a by omega]

/-- Every cube-full initial block with prime at least five has ratio at most four fifths. -/
theorem cubefull_initial_large_gain {p a E : Nat} (hp : 5 ≤ p)
    (ha : 3 ≤ a) (he : a < E)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    5 * (p * E + a + 1) ≤ 4 * p ^ a := by
  have hfirst := initial_block_ratio_bound (p := p) (r := 3)
    (by omega) (by decide) ha he hsmall hwidth
  have hscaled := Nat.mul_le_mul_left 5 hfirst
  have hcoefficient := cubefull_initial_large_coefficient hp
  have hsecond := Nat.mul_le_mul_right (p ^ a) hcoefficient
  have hproduct : (5 * (p * E + a + 1)) * p ^ 3 ≤
      (4 * p ^ a) * p ^ 3 := by
    calc
      (5 * (p * E + a + 1)) * p ^ 3 ≤
          (50 * (p + 1)) * p ^ a := by
        simpa only [← Nat.mul_assoc] using hscaled
      _ ≤ (4 * p ^ 3) * p ^ a := hsecond
      _ = (4 * p ^ a) * p ^ 3 := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hpositive : 0 < p ^ 3 := by
    have h := Nat.one_le_pow 3 p (by omega)
    omega
  exact Nat.le_of_mul_le_mul_right hproduct hpositive

/-- Prime three with exponent at least four also starts below its represented product. -/
theorem cubefull_initial_three_gain {a E : Nat} (ha : 4 ≤ a) (he : a < E)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    3 * E + a + 1 ≤ 3 ^ a := by
  have h := initial_block_ratio_bound (p := 3) (r := 4)
    (by decide) (by decide) ha he hsmall hwidth
  change (3 * E + a + 1) * 81 ≤ 40 * 3 ^ a at h
  omega

/-- Once the initial code plus one is below its factor, a nonincreasing suffix stays below. -/
theorem factor_tail_strict (xs : List FactorBlock) (c F : Nat)
    (hc : c + 1 ≤ F)
    (hxs : ∀ b, List.Mem b xs →
      b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
        b.primeWidth * b.exponentWidth ≤ b.prime ^ b.exponent) :
    factorCode xs c < F * factorProduct xs := by
  have h := factor_tail_bound xs c hxs
  have hscale := Nat.mul_le_mul_right (factorProduct xs) hc
  have hfull := Nat.le_trans h hscale
  omega

end OeisA67599Research

import WitegFiniteAbundance

/-! The dynamic slab jump in witeg4's `even_abundance.py`. The exact state
balance is cross-multiplied, so the proof uses only natural numbers. Here `x`
is the numerator of the processed ratio times the target denominator, `y` the
other cross product, and `a/b` the actual repeated-prime multiplier. -/
namespace WitegSlabJump

def jump (L x y : Nat) : Nat := max L (2 ^ (x / (y - x) + 1).log2)

private theorem product_le_shifted (xs : List Nat) :
    xs.prod ≤ (xs.map Nat.succ).prod := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih => exact Nat.mul_le_mul (Nat.le_succ p) ih

/-- With the actual repeated-prime multiplier strictly above one, every
partial processed product is strictly below the target, even when the
remaining ordinary list is empty. -/
theorem strict_of_balance {x y a b : Nat} {xs : List Nat} (hx : 0 < x)
    (ha : b < a) (positive : ∀ p ∈ xs, 0 < p)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) : x < y := by
  have hp := List.prod_pos_iff_forall_pos_nat.mpr positive
  have h₁ : x * b * xs.prod < x * a * xs.prod :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ha hx) hp
  have h₂ : x * a * xs.prod ≤ x * a * (xs.map Nat.succ).prod :=
    Nat.mul_le_mul_left _ (product_le_shifted xs)
  have h : x * b * xs.prod < y * b * xs.prod := by
    rw [← balance]
    exact Nat.lt_of_lt_of_le h₁ h₂
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h)

/-- Every remaining ordinary prime fits the strict one-factor test, excluding
the boundary at which its own factor would hit the target exactly. Equality would leave
no room for the strictly greater-than-one repeated contribution. -/
theorem factor_strict_of_balance {x y a b p : Nat} {xs : List Nat}
    (hx : 0 < x) (ha : b < a) (positive : ∀ q ∈ xs, 0 < q)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) (mem : p ∈ xs) :
    x * (p+1) < y * p := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  apply strict_of_balance (xs := before ++ after) (a := a) (b := b)
    (Nat.mul_pos hx (Nat.succ_pos _)) ha
  · intro q hq
    apply positive q
    simpa only [List.mem_append, List.mem_cons] using
      (List.mem_append.mp hq).imp_right (fun h => Or.inr h)
  · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at balance ⊢
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance

/-- The Python bit-length update preserves a lower bound on the entire
remaining ordinary list. This uses its exact natural-number quotient and
makes no primality or distinctness assumption. -/
theorem covers_remaining {L x y a b : Nat} {xs : List Nat}
    (hx : 0 < x) (ha : b < a) (positive : ∀ p ∈ xs, 0 < p)
    (lower : ∀ p ∈ xs, L ≤ p)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) :
    ∀ p ∈ xs, jump L x y ≤ p := by
  intro p hp
  have below := strict_of_balance hx ha positive balance
  have fits := factor_strict_of_balance hx ha positive balance hp
  have cutoff := WitegFiniteAbundance.abundance_gap_minimum below fits
  have dyadic := Nat.log2_self_le (Nat.succ_ne_zero (x / (y - x)))
  exact Nat.max_le.mpr ⟨lower p hp, Nat.le_trans dyadic cutoff⟩

end WitegSlabJump

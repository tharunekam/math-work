prelude
import EndpointSieve
import Init.Data.Nat.Div.Lemmas

namespace W388SmallEndpointProduct

open W388BitCover W388EndpointSieve

/-- Product of the integer row labels, allowing repeated factors. -/
def rowProduct : Rows → Nat
  | .one p _ _ => p
  | .merge a b => rowProduct a * rowProduct b

/-- The offset and nontriviality checks only involve the small row labels. -/
def rowsAligned (offset : Nat) : Rows → Bool
  | .one p r _ => decide (2 ≤ p ∧ (offset+r)%p=0)
  | .merge a b => rowsAligned offset a && rowsAligned offset b

/-- One modular inverse excludes every nontrivial factor of a row product,
    with a single reduction of the potentially much larger endpoint. -/
theorem excludes_factors {endpoint m inv : Nat}
    (checked : ((endpoint % m)*inv) % m = 1) :
    ∀ p, 2 ≤ p → p ∣ m → endpoint % p ≠ 0 := by
  intro p two pm zero
  have pe := Nat.dvd_of_mod_eq_zero zero
  have reduced := (Nat.dvd_mod_iff pm).2 pe
  have multiple := Nat.dvd_mul_right_of_dvd reduced inv
  have one := (Nat.dvd_mod_iff pm).2 multiple
  rw [checked] at one
  have := Nat.eq_one_of_dvd_one one
  omega

theorem rows_valid {offset a b m : Nat} (rows : Rows)
    (aligned : rowsAligned offset rows = true) (factors : rowProduct rows ∣ m)
    (ua : ∀ p, 2 ≤ p → p ∣ m → a%p ≠ 0)
    (ub : ∀ p, 2 ≤ p → p ∣ m → b%p ≠ 0) :
    rowsValid offset a b rows = true := by
  induction rows with
  | one p r k =>
    simp only [rowsAligned,decide_eq_true_eq] at aligned
    change p ∣ m at factors
    simp only [rowsValid,decide_eq_true_eq]
    exact ⟨aligned.2,ua p aligned.1 factors,ub p aligned.1 factors⟩
  | merge l r hl hr =>
    simp only [rowsAligned,Bool.and_eq_true] at aligned
    simp only [rowsValid,Bool.and_eq_true]
    exact ⟨hl aligned.1 (Nat.dvd_trans (Nat.dvd_mul_right _ _) factors),
      hr aligned.2 (Nat.dvd_trans (Nat.dvd_mul_left _ _) factors)⟩

theorem unit_block_product (offset width a b : Nat) (rows : Rows) (invA invB : Nat)
    (aligned : rowsAligned offset rows = true)
    (ua : ((a % rowProduct rows)*invA) % rowProduct rows = 1)
    (ub : ((b % rowProduct rows)*invB) % rowProduct rows = 1)
    (covered : rows.mask &&& intervalMask width = intervalMask width) :
    ∀ d, offset+1 ≤ d → d < offset+1+width → (¬ d ∣ a) ∧ ¬ d ∣ b := by
  exact unit_block offset width a b rows
    (rows_valid rows aligned (Nat.dvd_refl _) (excludes_factors ua) (excludes_factors ub)) covered

#print axioms excludes_factors
#print axioms rows_valid
#print axioms unit_block_product

end W388SmallEndpointProduct

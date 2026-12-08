import Init

/-! Bounds on the total 53-adic contribution of the prime factors of a seed component. -/
namespace DonorBudget

/-- Each row is a pair (q,s) with q+1 = 2 c 53^s. -/
def LargeResiduals (rows : List (Nat × Nat)) : Prop :=
  ∀ v ∈ rows, ∃ c : Nat, 1029 ≤ c ∧ v.1 + 1 = 2*c*53^v.2

theorem product_bound (rows : List (Nat × Nat)) (residuals : LargeResiduals rows) :
    2057^rows.length * 53^(rows.map Prod.snd).sum ≤ (rows.map Prod.fst).prod := by
  induction rows with
  | nil => simp
  | cons v rest ih =>
    obtain ⟨c, hc, eqn⟩ := residuals v (List.mem_cons_self ..)
    have power_pos : 0 < 53^v.2 := Nat.pow_pos (by decide)
    have bigger := Nat.mul_le_mul_right (53^v.2) (show 2058 ≤ 2*c by omega)
    have head : 2057 * 53^v.2 ≤ v.1 := by omega
    have tail := ih (fun u hu => residuals u (List.mem_cons_of_mem v hu))
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_succ,
      Nat.pow_add]
    calc
      _ = (2057 * 53^v.2) * (2057^rest.length * 53^(rest.map Prod.snd).sum) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul head tail

private theorem gap_of_product {m total count minimum gap : Nat}
    (budget : 2 * (2057^count * 53^total) ≤ 53^m + 1) (enough : minimum ≤ count)
    (threshold : 53^gap + 1 < 2 * 2057^minimum) : total + (gap + 1) ≤ m := by
  by_cases done_ : total + (gap + 1) ≤ m
  · exact done_
  · have exp_bound : m ≤ gap + total := by omega
    have small := Nat.pow_le_pow_right (show 0 < 53 by decide) exp_bound
    rw [Nat.pow_add] at small
    have positive : 0 < 53^total := Nat.pow_pos (by decide)
    have lower := Nat.pow_le_pow_right (show 0 < 2057 by decide) enough
    have impossible : 53^m + 1 < 53^m + 1 := calc
      53^m + 1 ≤ (53^gap + 1) * 53^total := by rw [Nat.add_one_mul]; omega
      _ < (2 * 2057^minimum) * 53^total := Nat.mul_lt_mul_of_pos_right threshold positive
      _ = 2 * (2057^minimum * 53^total) := Nat.mul_assoc ..
      _ ≤ 2 * (2057^count * 53^total) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ lower)
      _ ≤ 53^m + 1 := budget
    exact False.elim (Nat.lt_irrefl _ impossible)

/-- Two seed primes leave at least five units of valuation, and four leave at least eight.
The exponent m is that of the factored component, which can be smaller than v₅₃(n). -/
theorem level18_deficits (rows : List (Nat × Nat)) (m : Nat) (residuals : LargeResiduals rows)
    (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod) :
    (2 ≤ rows.length → (rows.map Prod.snd).sum + 5 ≤ m) ∧
    (4 ≤ rows.length → (rows.map Prod.snd).sum + 8 ≤ m) := by
  have budget := Nat.mul_le_mul_left 2 (product_bound rows residuals)
  rw [← factorization] at budget
  exact ⟨fun two => gap_of_product (gap := 4) budget two (by decide +kernel),
         fun four => gap_of_product (gap := 7) budget four (by decide +kernel)⟩

/-- If the outside donors and the listed donors account for the whole exponent e, the
outside donors must cover the difference e-m as well as the seed component's deficit. -/
theorem outside_level18 (rows : List (Nat × Nat)) (m e outside : Nat)
    (residuals : LargeResiduals rows) (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    (2 ≤ rows.length → e - m + 5 ≤ outside) ∧ (4 ≤ rows.length → e - m + 8 ≤ outside) := by
  obtain ⟨two, four⟩ := level18_deficits rows m residuals factorization
  constructor
  · intro count
    have := two count
    omega
  · intro count
    have := four count
    omega

end DonorBudget

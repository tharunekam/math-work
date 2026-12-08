import Init

/-! Scalar bounds for a seed product with one marked row of exponent zero. -/

namespace SeedMarkedScalar

/-- Multiply the individual row bounds while accumulating their exponents. -/
theorem product_bound {rows : List (Nat × Nat)} {B : Nat}
    (row_bound : ∀ v ∈ rows, B * 53 ^ v.2 ≤ v.1) :
    B ^ rows.length * 53 ^ (rows.map Prod.snd).sum ≤ (rows.map Prod.fst).prod := by
  induction rows with
  | nil => simp
  | cons v rest ih =>
    have head := row_bound v (List.mem_cons_self ..)
    have tail := ih (fun w hw => row_bound w (List.mem_cons_of_mem v hw))
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.prod_cons,
      Nat.pow_succ, Nat.pow_add]
    calc
      _ = (B * 53 ^ v.2) * (B ^ rest.length * 53 ^ (rest.map Prod.snd).sum) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul head tail

/-- Separate one marked occurrence, including when the row list contains repetitions. -/
theorem marked_product_bound {rows : List (Nat × Nat)} {B p P : Nat}
    (row_bound : ∀ v ∈ rows, B * 53 ^ v.2 ≤ v.1)
    (marked : (p, 0) ∈ rows) (lower : P ≤ p) :
    P * B ^ (rows.length - 1) * 53 ^ (rows.map Prod.snd).sum ≤
      (rows.map Prod.fst).prod := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem marked
  have rest_bound : ∀ v ∈ left ++ right, B * 53 ^ v.2 ≤ v.1 := by
    intro v hv
    apply row_bound v
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
  have length_eq : (left ++ (p, 0) :: right).length - 1 = (left ++ right).length := by
    simp only [List.length_append, List.length_cons]
    omega
  have sum_eq : ((left ++ (p, 0) :: right).map Prod.snd).sum =
      ((left ++ right).map Prod.snd).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.zero_add]
  have product_eq : ((left ++ (p, 0) :: right).map Prod.fst).prod =
      p * ((left ++ right).map Prod.fst).prod := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ac_rfl
  rw [length_eq, sum_eq, product_eq, Nat.mul_assoc]
  exact Nat.mul_le_mul lower (product_bound rest_bound)

/-- Cancel the total valuation from the exact seed factorization. -/
theorem marked_scalar {rows : List (Nat × Nat)} {m B p P : Nat}
    (factorization : 53 ^ m + 1 = 2 * (rows.map Prod.fst).prod)
    (row_bound : ∀ v ∈ rows, B * 53 ^ v.2 ≤ v.1)
    (marked : (p, 0) ∈ rows) (lower : P ≤ p) :
    2 * P * B ^ (rows.length - 1) ≤ 53 ^ (m - (rows.map Prod.snd).sum) + 1 := by
  let S := (rows.map Prod.snd).sum
  have budget : (2 * P * B ^ (rows.length - 1)) * 53 ^ S ≤ 53 ^ m + 1 := calc
    _ = 2 * (P * B ^ (rows.length - 1) * 53 ^ S) := by ac_rfl
    _ ≤ 2 * (rows.map Prod.fst).prod :=
      Nat.mul_le_mul_left 2 (marked_product_bound row_bound marked lower)
    _ = _ := factorization.symm
  have positive : 0 < 53 ^ S := Nat.pow_pos (by decide)
  have scale : 53 ^ m ≤ 53 ^ (m-S) * 53 ^ S := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := 53 ^ S) _ positive
  calc
    _ ≤ 53 ^ m + 1 := budget
    _ ≤ (53 ^ (m-S) + 1) * 53 ^ S := by
      rw [Nat.add_one_mul]
      exact Nat.add_le_add scale positive

end SeedMarkedScalar

import Init

/- Integer product estimates for W154's dyadic supplier-subtree argument.
   The list stores each vertex together with its own rank.
   Formal adaptation: sess-20261211-2242-f2f3. -/

namespace DyadicRankF2f3

def vertexProduct (rows : List (Nat × Nat)) : Nat :=
  (rows.map Prod.fst).prod

def rankSum (rows : List (Nat × Nat)) : Nat :=
  (rows.map Prod.snd).sum

@[simp] theorem vertexProduct_nil : vertexProduct [] = 1 := rfl

@[simp] theorem vertexProduct_cons (row : Nat × Nat) (rows : List (Nat × Nat)) :
    vertexProduct (row :: rows) = row.1 * vertexProduct rows := rfl

@[simp] theorem rankSum_nil : rankSum [] = 0 := rfl

@[simp] theorem rankSum_cons (row : Nat × Nat) (rows : List (Nat × Nat)) :
    rankSum (row :: rows) = row.2 + rankSum rows := rfl

private theorem power_cons (A h n S : Nat) :
    2 ^ (A * (n + 1) + (h + S)) =
      2 ^ (A + h) * 2 ^ (A * n + S) := by
  rw [← Nat.pow_add]
  apply congrArg (fun e => 2 ^ e)
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem factor_cons (v P D n : Nat) :
    (v * D) * (P * D ^ n) = (v * P) * D ^ (n + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

/-- Weak factor bounds multiply even for the empty list. -/
theorem scaled_product_bound_le (rows : List (Nat × Nat)) (A D : Nat)
    (bounds : ∀ row ∈ rows, 2 ^ (A + row.2) ≤ row.1 * D) :
    2 ^ (A * rows.length + rankSum rows) ≤ vertexProduct rows * D ^ rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have first := bounds row (List.mem_cons_self ..)
    have rest := ih (fun r hr => bounds r (List.mem_cons_of_mem row hr))
    change 2 ^ (A * (rows.length + 1) + (row.2 + rankSum rows)) ≤
      (row.1 * vertexProduct rows) * D ^ (rows.length + 1)
    calc
      _ = 2 ^ (A + row.2) * 2 ^ (A * rows.length + rankSum rows) :=
        power_cons A row.2 rows.length (rankSum rows)
      _ ≤ (row.1 * D) * (vertexProduct rows * D ^ rows.length) :=
        Nat.mul_le_mul first rest
      _ = _ := factor_cons row.1 (vertexProduct rows) D rows.length

/-- Strict factor bounds give a strict scaled product for every nonempty list. -/
theorem scaled_product_bound (rows : List (Nat × Nat)) (A D : Nat)
    (nonempty : rows ≠ [])
    (bounds : ∀ row ∈ rows, 2 ^ (A + row.2) < row.1 * D) :
    2 ^ (A * rows.length + rankSum rows) < vertexProduct rows * D ^ rows.length := by
  cases rows with
  | nil => exact (nonempty rfl).elim
  | cons row rows =>
    have first := bounds row (List.mem_cons_self ..)
    have rest := scaled_product_bound_le rows A D
      (fun r hr => Nat.le_of_lt (bounds r (List.mem_cons_of_mem row hr)))
    change 2 ^ (A * (rows.length + 1) + (row.2 + rankSum rows)) <
      (row.1 * vertexProduct rows) * D ^ (rows.length + 1)
    calc
      _ = 2 ^ (A + row.2) * 2 ^ (A * rows.length + rankSum rows) :=
        power_cons A row.2 rows.length (rankSum rows)
      _ < (row.1 * D) * (vertexProduct rows * D ^ rows.length) :=
        Nat.mul_lt_mul_of_lt_of_le' first rest (Nat.pow_pos (by decide))
      _ = _ := factor_cons row.1 (vertexProduct rows) D rows.length

/-- A denominator no larger than the numerator scale allows excess factors
to be cancelled without weakening a strict lower bound. -/
theorem cancel_surplus_factors (P D X B N L : Nat)
    (dom : D ≤ X) (keep : L ≤ N)
    (bound : B * X ^ N < P * D ^ N) :
    B * X ^ L < P * D ^ L := by
  have split : L + (N - L) = N := by omega
  have comparison : (B * X ^ L) * D ^ (N - L) <
      (P * D ^ L) * D ^ (N - L) := by
    calc
      _ ≤ (B * X ^ L) * X ^ (N - L) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dom _)
      _ = B * X ^ N := by rw [Nat.mul_assoc, ← Nat.pow_add, split]
      _ < P * D ^ N := bound
      _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, split]
  exact Nat.lt_of_mul_lt_mul_right comparison

/-- The numerical product estimate after retaining only `L` denominator
factors. No primality, distinctness or graph assumption is needed here. -/
theorem dyadic_product_bound (rows : List (Nat × Nat)) (L : Nat)
    (hL : 2 ≤ L) (enough : L ≤ rows.length)
    (bounds : ∀ row ∈ rows, 2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1)) :
    2 ^ (2 * L * L + rankSum rows) < vertexProduct rows * (2 ^ L + 1) ^ L := by
  have nonempty : rows ≠ [] := by
    intro empty
    rw [empty] at enough
    simp only [List.length_nil] at enough
    omega
  have first := scaled_product_bound rows (2 * L) (2 ^ L + 1) nonempty bounds
  have baseLarge : 2 ≤ 2 ^ L := by
    have growth := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L by omega)
    simpa only [Nat.pow_one] using growth
  have square : 2 ^ L + 1 ≤ 2 ^ L * 2 ^ L := by
    have growth := Nat.mul_le_mul_left (2 ^ L) baseLarge
    omega
  have dom : 2 ^ L + 1 ≤ 2 ^ (2 * L) := by
    have twice : 2 * L = L + L := by omega
    rw [twice, Nat.pow_add]
    exact square
  have product : 2 ^ (rankSum rows) * (2 ^ (2 * L)) ^ rows.length <
      vertexProduct rows * (2 ^ L + 1) ^ rows.length := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm]
    exact first
  have reduced := cancel_surplus_factors (vertexProduct rows) (2 ^ L + 1)
    (2 ^ (2 * L)) (2 ^ (rankSum rows)) rows.length L dom enough product
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm] at reduced
  exact reduced

end DyadicRankF2f3

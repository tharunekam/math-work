import lemmas.DyadicRankF2f3.Rank
import lemmas.DyadicRankF2f3.Denominator
import lemmas.DyadicRankF2f3.Product

/-!
# From exact dyadic masses and vertex bounds to a quadratic product bound

These conditional arithmetic statements assemble the numerical steps of W154's
supplier-subtree argument. The mass and vertex inequalities are explicit inputs;
no supplier-forest identity is postulated or silently imported.

Original mathematical argument: W154.
Formalization: sess-20261211-2242-f2f3.
-/

namespace DyadicRankF2f3

/-- Removing the common denominator loses at most one binary digit. -/
theorem product_value_bound (P S L : Nat) (hL : 2 ≤ L)
    (scaled : 2 ^ (2 * L * L + S) < P * (2 ^ L + 1) ^ L) :
    2 ^ (L * L + S - 1) < P := by
  have hd := dyadic_denominator_bound L hL
  have ht : 2 ^ (2 * L * L + S) < P * 2 ^ (L * L + 1) :=
    Nat.lt_of_lt_of_le scaled (Nat.mul_le_mul_left P (Nat.le_of_lt hd))
  have square_pos : 0 < L * L := Nat.mul_pos (by omega) (by omega)
  have exponent : (L * L + S - 1) + (L * L + 1) = 2 * L * L + S := by
    rw [Nat.mul_assoc]
    omega
  rw [← exponent, Nat.pow_add] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

/-- Weak dyadic mass threshold plus the actual vertex/rank inequalities imply
an exact quadratic lower bound on the product of all vertex values. -/
theorem dyadic_quadratic_product (rows : List (Nat × Nat)) (H L : Nat)
    (hL : 2 ≤ L) (hLH : L ≤ H)
    (below : mass H (rows.map Prod.snd) < 2 ^ H)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H (rows.map Prod.snd))
    (bounds : ∀ row ∈ rows, 2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1)) :
    2 ^ (L * L + triangle L - 1) < vertexProduct rows := by
  have budget := dyadic_rank_budget (rows.map Prod.snd) H L below hLH near
  have enough : L ≤ rows.length := by simpa only [List.length_map] using budget.1
  have ranks : triangle L ≤ rankSum rows := by
    have h := budget.2
    rw [← twice_triangle L] at h
    change triangle L ≤ (rows.map Prod.snd).sum
    omega
  have scaled := dyadic_product_bound rows L hL enough bounds
  have product := product_value_bound (vertexProduct rows) (rankSum rows) L hL scaled
  have exponent : L * L + triangle L - 1 ≤ L * L + rankSum rows - 1 := by omega
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) exponent) product

/-- Strict mass threshold strengthens the rank contribution by a full layer. -/
theorem dyadic_quadratic_product_strict (rows : List (Nat × Nat)) (H L : Nat)
    (hL : 2 ≤ L) (hLH : L ≤ H)
    (below : mass H (rows.map Prod.snd) < 2 ^ H)
    (near : 2 ^ H - 2 ^ (H - L) < mass H (rows.map Prod.snd))
    (bounds : ∀ row ∈ rows, 2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1)) :
    2 ^ (L * L + triangle (L + 1) - 1) < vertexProduct rows := by
  have budget := dyadic_rank_budget_strict (rows.map Prod.snd) H L below hLH near
  have enough : L ≤ rows.length := by
    have h := budget.1
    simp only [List.length_map] at h
    omega
  have ranks : triangle (L + 1) ≤ rankSum rows := by
    have h := budget.2
    rw [← twice_triangle (L + 1)] at h
    change triangle (L + 1) ≤ (rows.map Prod.snd).sum
    omega
  have scaled := dyadic_product_bound rows L hL enough bounds
  have product := product_value_bound (vertexProduct rows) (rankSum rows) L hL scaled
  have exponent : L * L + triangle (L + 1) - 1 ≤ L * L + rankSum rows - 1 := by omega
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) exponent) product

/-- The triangular exponent is at least the advertised quadratic exponent. -/
theorem quadratic_exponent (L : Nat) (hL : 2 ≤ L) :
    3 * L * L / 2 ≤ L * L + triangle L - 1 := by
  have ht := twice_triangle L
  simp only [Nat.mul_add, Nat.mul_one] at ht
  rw [Nat.mul_assoc]
  omega

/-- A convenient integer form of the bound with exponent floor(3L²/2). -/
theorem dyadic_three_halves_product (rows : List (Nat × Nat)) (H L : Nat)
    (hL : 2 ≤ L) (hLH : L ≤ H)
    (below : mass H (rows.map Prod.snd) < 2 ^ H)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H (rows.map Prod.snd))
    (bounds : ∀ row ∈ rows, 2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1)) :
    2 ^ (3 * L * L / 2) < vertexProduct rows := by
  exact Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (quadratic_exponent L hL))
    (dyadic_quadratic_product rows H L hL hLH below near bounds)

/-- Divisibility transfers the product bound to a positive ambient integer. -/
theorem dyadic_quadratic_ambient (rows : List (Nat × Nat)) (n H L : Nat)
    (n_positive : 0 < n) (divides : vertexProduct rows ∣ n)
    (hL : 2 ≤ L) (hLH : L ≤ H)
    (below : mass H (rows.map Prod.snd) < 2 ^ H)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H (rows.map Prod.snd))
    (bounds : ∀ row ∈ rows, 2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1)) :
    2 ^ (L * L + triangle L - 1) < n := by
  exact Nat.lt_of_lt_of_le
    (dyadic_quadratic_product rows H L hL hLH below near bounds)
    (Nat.le_of_dvd n_positive divides)

/-- The 200-billion level cutoff yields the stated 6·10^22 binary exponent,
provided the actual mass, vertex inequalities and ambient divisibility hold. -/
theorem large_level_ambient (rows : List (Nat × Nat)) (n H L : Nat)
    (n_positive : 0 < n) (divides : vertexProduct rows ∣ n)
    (large : 200000000000 ≤ L) (hLH : L ≤ H)
    (below : mass H (rows.map Prod.snd) < 2 ^ H)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H (rows.map Prod.snd))
    (bounds : ∀ row ∈ rows, 2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1)) :
    2 ^ 60000000000000000000000 < n := by
  have square : 40000000000000000000000 ≤ L * L := Nat.mul_le_mul large large
  have exponent : 60000000000000000000000 ≤ 3 * L * L / 2 := by
    rw [Nat.mul_assoc]
    omega
  have product := dyadic_three_halves_product rows H L (by omega) hLH below near bounds
  have monotone : ∀ k : Nat, k ≤ 3 * L * L / 2 → 2 ^ k < n := by
    intro k hk
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (n := 2) (by decide) hk)
      (Nat.lt_of_lt_of_le product (Nat.le_of_dvd n_positive divides))
  exact monotone 60000000000000000000000 exponent

end DyadicRankF2f3

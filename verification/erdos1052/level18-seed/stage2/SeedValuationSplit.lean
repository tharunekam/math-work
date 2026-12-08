import Init

namespace SeedValuationSplit

private theorem sign_step {d x y : Int} (hx : d ∣ x+1) :
    (d ∣ y-1 → d ∣ x*y+1) ∧ (d ∣ y+1 → d ∣ x*y-1) := by
  obtain ⟨i, hi⟩ := hx
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨i*y-j, ?_⟩
    calc
      x*y+1 = (x+1)*y-(y-1) := by grind
      _ = d*(i*y-j) := by rw [hi, hj]; grind
  · rintro ⟨j, hj⟩
    refine ⟨i*y-j, ?_⟩
    calc
      x*y-1 = (x+1)*y-(y+1) := by grind
      _ = d*(i*y-j) := by rw [hi, hj]; grind

/-- The parity of the number of factors congruent to -1 determines the product's sign. -/
theorem product_parity (d : Nat) (xs : List Nat) (factors : ∀ x ∈ xs, d ∣ x+1) :
    (xs.length%2 = 0 → (d : Int) ∣ (xs.prod : Int)-1) ∧
    (xs.length%2 = 1 → (d : Int) ∣ (xs.prod : Int)+1) := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  | cons x xs ih =>
    have h : (d : Int) ∣ (x : Int)+1 := Int.ofNat_dvd.mpr (factors x (List.mem_cons_self ..))
    have step := @sign_step (d : Int) (x : Int) (xs.prod : Int) h
    have tail := ih (fun y hy => factors y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons]
    exact ⟨fun even => step.2 (tail.2 (by omega)), fun odd => step.1 (tail.1 (by omega))⟩

/-- A product of factors congruent to -1 has one of the two signs modulo d. -/
theorem product_sign (d : Nat) (xs : List Nat) (factors : ∀ x ∈ xs, d ∣ x+1) :
    (d : Int) ∣ (xs.prod : Int)-1 ∨ (d : Int) ∣ (xs.prod : Int)+1 := by
  obtain ⟨even, odd⟩ := product_parity d xs factors
  by_cases h : xs.length%2 = 0
  · exact Or.inl (even h)
  · exact Or.inr (odd (by omega))

/-- From n+1 = X*prod and n divisible by d, the sign of the product bounds d by X+1. -/
theorem sign_bound {n d X : Nat} (xs : List Nat) (larger : 1 < X)
    (divides : d ∣ n) (form : n+1 = X*xs.prod) (factors : ∀ x ∈ xs, d ∣ x+1) :
    d ≤ X+1 := by
  have eqn : (n : Int)+1 = (X : Int)*(xs.prod : Int) := congrArg Int.ofNat form
  have whole : (d : Int) ∣ (X : Int)*(xs.prod : Int)-1 := by
    have hd : (d : Int) ∣ (n : Int) := Int.ofNat_dvd.mpr divides
    rwa [← eqn, Int.add_sub_cancel]
  obtain ⟨k, hk⟩ := whole
  rcases product_sign d xs factors with ⟨j, hj⟩ | ⟨j, hj⟩
  · have minus : (d : Int) ∣ (X : Int)-1 := by
      refine ⟨k-X*j, ?_⟩
      calc
        (X : Int)-1 = ((X : Int)*xs.prod-1)-X*((xs.prod : Int)-1) := by grind
        _ = d*(k-X*j) := by rw [hk, hj]; grind
    have small := Int.le_of_dvd (by omega : 0 < (X : Int)-1) minus
    omega
  · have plus : (d : Int) ∣ (X : Int)+1 := by
      refine ⟨X*j-k, ?_⟩
      calc
        (X : Int)+1 = X*((xs.prod : Int)+1)-((X : Int)*xs.prod-1) := by grind
        _ = d*(X*j-k) := by rw [hk, hj]; grind
    have small := Int.le_of_dvd (by omega : 0 < (X : Int)+1) plus
    omega

/-- The usual seed form with a positive residual gives both row hypotheses. -/
theorem row_bounds {q c s : Nat} (residual : 0 < c) (form : q+1 = 2*c*53^s) :
    53^s ≤ q ∧ 53^s ∣ q+1 := by
  have weight := Nat.mul_le_mul_right (53^s) (show 2 ≤ 2*c by omega)
  have positive : 0 < 53^s := Nat.pow_pos (by decide)
  exact ⟨by omega, ⟨2*c, form.trans (Nat.mul_comm _ _)⟩⟩

theorem valuation_product (rows : List (Nat × Nat)) (lower : ∀ v ∈ rows, 53^v.2 ≤ v.1) :
    53^(rows.map Prod.snd).sum ≤ (rows.map Prod.fst).prod := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add]
    exact Nat.mul_le_mul (lower v (List.mem_cons_self ..))
      (ih (fun u hu => lower u (List.mem_cons_of_mem _ hu)))

/-- If V is positive and the remaining product is at least 53^V, the
complementary factor 2*A is at most 53^(m-V). -/
theorem complement_bound {A B V m : Nat} (positive : 0 < V)
    (lower : 53^V ≤ B) (form : 53^m+1 = 2*A*B) :
    V ≤ m ∧ 2*A ≤ 53^(m-V) := by
  have apos : 0 < A := by
    cases A with
    | zero => simp at form
    | succ => omega
  have budget : 2*A*53^V ≤ 53^m+1 := by
    rw [form]
    exact Nat.mul_le_mul_left (2*A) lower
  have at_least_two := Nat.mul_le_mul_right (53^V) (show 2 ≤ 2*A by omega)
  have small := Nat.le_trans at_least_two budget
  have half_le {x y : Nat} (h : 2*x ≤ y+1) : x ≤ y := by omega
  have size : 53^V ≤ 53^m := half_le small
  have vm := (Nat.pow_le_pow_iff_right (by decide : 1 < 53)).mp size
  refine ⟨vm, ?_⟩
  by_cases bound : 2*A ≤ 53^(m-V)
  · exact bound
  · have high := Nat.mul_le_mul_right (53^V) (show 53^(m-V)+1 ≤ 2*A by omega)
    rw [Nat.add_one_mul, ← Nat.pow_add, Nat.sub_add_cancel vm] at high
    have big : 1 < 53^V := Nat.pow_lt_pow_of_lt (by decide : 1 < 53) positive
    omega

/-- A positive-valuation suffix forces its least exponent b into the deficit:
its total valuation plus b is at most the exponent of the whole component.
The complementary product is A, and any common lower bound b can be used. -/
theorem split_min_bound {rows : List (Nat × Nat)} {A m b : Nat}
    (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (row : ∀ v ∈ rows, 53^v.2 ≤ v.1 ∧ 53^v.2 ∣ v.1+1)
    (minimum : ∀ v ∈ rows, b ≤ v.2) (positive : 0 < (rows.map Prod.snd).sum) :
    b + (rows.map Prod.snd).sum ≤ m := by
  have lower := valuation_product rows (fun v hv => (row v hv).1)
  obtain ⟨vm, complement⟩ := complement_bound positive lower form
  have bV : b ≤ (rows.map Prod.snd).sum := by
    cases rows with
    | nil => simp at positive
    | cons v rest =>
      have h := minimum v (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons]
      omega
  have larger : 1 < 2*A := by
    cases A with
    | zero => simp at form
    | succ => omega
  have signed := sign_bound (rows.map Prod.fst) larger
    (Nat.pow_dvd_pow 53 (Nat.le_trans bV vm)) form (by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      exact Nat.dvd_trans (Nat.pow_dvd_pow 53 (minimum v hv)) (row v hv).2)
  let gap := m-(rows.map Prod.snd).sum
  change 2*A ≤ 53^gap at complement
  have pos : 0 < 53^gap := Nat.pow_pos (by decide)
  have strict : 53^b < 53^(gap+1) := by rw [Nat.pow_succ]; omega
  have exponent := (Nat.pow_lt_pow_iff_right (by decide : 1 < 53)).mp strict
  dsimp [gap] at exponent
  omega

end SeedValuationSplit

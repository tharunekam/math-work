import DonorBudget

/-! Valuation deficits when a distinguished seed supplies no factor of 53. -/
namespace NonDonorBudget

open DonorBudget (LargeResiduals)

/-- Remove one occurrence of (p,0). The remaining exponents still sum to the original total. -/
theorem distinguished_product_bound (rows : List (Nat × Nat)) (p P : Nat)
    (residuals : LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p) :
    P * 2057^(rows.length-1) * 53^(rows.map Prod.snd).sum ≤ (rows.map Prod.fst).prod := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem marked
  have remaining : LargeResiduals (left ++ right) := by
    intro v hv
    apply residuals v
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
  have length_eq : (left ++ (p,0) :: right).length - 1 = (left ++ right).length := by
    simp only [List.length_append, List.length_cons]
    omega
  have sum_eq : ((left ++ (p,0) :: right).map Prod.snd).sum = ((left ++ right).map Prod.snd).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.zero_add]
  have prod_eq : ((left ++ (p,0) :: right).map Prod.fst).prod = p * ((left ++ right).map Prod.fst).prod := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ac_rfl
  rw [length_eq, sum_eq, prod_eq, Nat.mul_assoc]
  exact Nat.mul_le_mul lower (DonorBudget.product_bound (left ++ right) remaining)

private theorem gap_of_product {m total coefficient d : Nat}
    (budget : coefficient * 53^total ≤ 53^m + 1) (threshold : 53^d + 1 < coefficient) :
    total + (d+1) ≤ m := by
  by_cases done_ : total + (d+1) ≤ m
  · exact done_
  · have small := Nat.pow_le_pow_right (show 0 < 53 by decide) (show m ≤ d + total by omega)
    rw [Nat.pow_add] at small
    have positive : 0 < 53^total := Nat.pow_pos (by decide)
    have impossible : 53^m + 1 < 53^m + 1 := calc
      53^m + 1 ≤ (53^d + 1) * 53^total := by rw [Nat.add_one_mul]; omega
      _ < coefficient * 53^total := Nat.mul_lt_mul_of_pos_right threshold positive
      _ ≤ 53^m + 1 := budget
    exact False.elim (Nat.lt_irrefl _ impossible)

/-- The order bound on p gives deficits 6 and 10. The stronger progression bound gives
11 and 15. Each pair is indexed by a factor count of at least two or at least four. -/
theorem level18_deficits (rows : List (Nat × Nat)) (m p : Nat) (residuals : LargeResiduals rows)
    (marked : (p,0) ∈ rows) (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod) :
    (524289 ≤ p →
      (2 ≤ rows.length → (rows.map Prod.snd).sum + 6 ≤ m) ∧
      (4 ≤ rows.length → (rows.map Prod.snd).sum + 10 ≤ m)) ∧
    (786432000000002 ≤ p →
      (2 ≤ rows.length → (rows.map Prod.snd).sum + 11 ≤ m) ∧
      (4 ≤ rows.length → (rows.map Prod.snd).sum + 15 ≤ m)) := by
  have gap (P k d : Nat) (lo : P ≤ p) (count : k ≤ rows.length-1)
      (threshold : 53^d + 1 < 2*P*2057^k) : (rows.map Prod.snd).sum + (d+1) ≤ m := by
    apply gap_of_product (coefficient := 2*P*2057^k) _ threshold
    have scale := Nat.mul_le_mul_left (2*P) (Nat.pow_le_pow_right (show 0 < 2057 by decide) count)
    calc
      _ ≤ (2*P*2057^(rows.length-1)) * 53^(rows.map Prod.snd).sum := Nat.mul_le_mul_right _ scale
      _ = 2 * (P * 2057^(rows.length-1) * 53^(rows.map Prod.snd).sum) := by ac_rfl
      _ ≤ 2 * (rows.map Prod.fst).prod :=
        Nat.mul_le_mul_left 2 (distinguished_product_bound rows p P residuals marked lo)
      _ = 53^m + 1 := factorization.symm
  exact
    ⟨fun lo => ⟨fun h => gap 524289 1 5 lo (by omega) (by decide +kernel),
                fun h => gap 524289 3 9 lo (by omega) (by decide +kernel)⟩,
     fun lo => ⟨fun h => gap 786432000000002 1 10 lo (by omega) (by decide +kernel),
                fun h => gap 786432000000002 3 14 lo (by omega) (by decide +kernel)⟩⟩

/-- Transfer the four component deficits to the outside donors using the full valuation identity. -/
theorem outside_level18 (rows : List (Nat × Nat)) (m e outside p : Nat) (residuals : LargeResiduals rows)
    (marked : (p,0) ∈ rows) (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    (524289 ≤ p → (2 ≤ rows.length → e-m+6 ≤ outside) ∧ (4 ≤ rows.length → e-m+10 ≤ outside)) ∧
    (786432000000002 ≤ p → (2 ≤ rows.length → e-m+11 ≤ outside) ∧ (4 ≤ rows.length → e-m+15 ≤ outside)) := by
  obtain ⟨order, progression⟩ := level18_deficits rows m p residuals marked factorization
  have transfer {d : Nat} (h : (rows.map Prod.snd).sum + d ≤ m) : e-m+d ≤ outside := by omega
  exact ⟨fun lo => ⟨fun h => transfer ((order lo).1 h), fun h => transfer ((order lo).2 h)⟩,
         fun lo => ⟨fun h => transfer ((progression lo).1 h), fun h => transfer ((progression lo).2 h)⟩⟩

end NonDonorBudget

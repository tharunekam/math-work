import NonDonorBudget

/-! Donor deficits when two different seed primes contribute no factor of 53. -/
namespace TwoNonDonors

open DonorBudget (LargeResiduals)

/-- Keep the full lower bounds for two marked rows, retaining all 53-powers in the remaining rows. -/
theorem product_bound (rows : List (Nat × Nat)) (p q P Q : Nat) (residuals : LargeResiduals rows)
    (markedP : (p,0) ∈ rows) (markedQ : (q,0) ∈ rows) (different : p ≠ q)
    (lowerP : P ≤ p) (lowerQ : Q ≤ q) :
    P*Q * 2057^(rows.length-2) * 53^(rows.map Prod.snd).sum ≤ (rows.map Prod.fst).prod := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem markedP
  have remaining : LargeResiduals (left ++ right) := by
    intro v hv
    apply residuals v
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
  have second : (q,0) ∈ left ++ right := by
    rcases List.mem_append.mp markedQ with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · rcases List.mem_cons.mp h with eq | h
      · exact False.elim (different (congrArg Prod.fst eq).symm)
      · exact List.mem_append.mpr (Or.inr h)
  have tail := NonDonorBudget.distinguished_product_bound (left ++ right) q Q remaining second lowerQ
  have length_eq : (left ++ (p,0) :: right).length - 2 = (left ++ right).length - 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  have sum_eq : ((left ++ (p,0) :: right).map Prod.snd).sum = ((left ++ right).map Prod.snd).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.zero_add]
  have prod_eq : ((left ++ (p,0) :: right).map Prod.fst).prod = p * ((left ++ right).map Prod.fst).prod := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ac_rfl
  rw [length_eq, sum_eq, prod_eq]
  calc
    _ = P * (Q * 2057^((left ++ right).length-1) * 53^((left ++ right).map Prod.snd).sum) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul lowerP tail

private theorem gap_of_product {m total coefficient d : Nat}
    (budget : coefficient * 53^total ≤ 53^m + 1) (threshold : 53^d + 1 < coefficient) :
    total + (d+1) ≤ m := by
  by_cases bound : total + (d+1) ≤ m
  · exact bound
  · have small := Nat.pow_le_pow_right (show 0 < 53 by decide) (show m ≤ d + total by omega)
    rw [Nat.pow_add] at small
    have positive : 0 < 53^total := Nat.pow_pos (by decide)
    have impossible : 53^m + 1 < 53^m + 1 := calc
      53^m + 1 ≤ (53^d + 1) * 53^total := by rw [Nat.add_one_mul]; omega
      _ < coefficient * 53^total := Nat.mul_lt_mul_of_pos_right threshold positive
      _ ≤ 53^m + 1 := budget
    exact False.elim (Nat.lt_irrefl _ impossible)

/-- Two zero rows give deficits 7 and 11 from the order bound, or 18 and 22
from the progression bound. The second conclusion in each pair uses four seed rows. -/
theorem level18_deficits (rows : List (Nat × Nat)) (m p q : Nat) (residuals : LargeResiduals rows)
    (markedP : (p,0) ∈ rows) (markedQ : (q,0) ∈ rows) (different : p ≠ q)
    (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod) :
    (524289 ≤ p → 524289 ≤ q →
      (rows.map Prod.snd).sum + 7 ≤ m ∧ (4 ≤ rows.length → (rows.map Prod.snd).sum + 11 ≤ m)) ∧
    (786432000000002 ≤ p → 786432000000002 ≤ q →
      (rows.map Prod.snd).sum + 18 ≤ m ∧ (4 ≤ rows.length → (rows.map Prod.snd).sum + 22 ≤ m)) := by
  have gap (P k d : Nat) (lp : P ≤ p) (lq : P ≤ q) (count : k ≤ rows.length-2)
      (threshold : 53^d + 1 < 2*(P*P)*2057^k) : (rows.map Prod.snd).sum + (d+1) ≤ m := by
    apply gap_of_product (coefficient := 2*(P*P)*2057^k) _ threshold
    have scale := Nat.mul_le_mul_left (2*(P*P)) (Nat.pow_le_pow_right (show 0 < 2057 by decide) count)
    calc
      _ ≤ (2*(P*P)*2057^(rows.length-2)) * 53^(rows.map Prod.snd).sum := Nat.mul_le_mul_right _ scale
      _ = 2 * (P*P * 2057^(rows.length-2) * 53^(rows.map Prod.snd).sum) := by ac_rfl
      _ ≤ 2 * (rows.map Prod.fst).prod :=
        Nat.mul_le_mul_left 2 (product_bound rows p q P P residuals markedP markedQ different lp lq)
      _ = 53^m + 1 := factorization.symm
  exact
    ⟨fun lp lq => ⟨gap 524289 0 6 lp lq (Nat.zero_le _) (by decide +kernel),
                   fun h => gap 524289 2 10 lp lq (by omega) (by decide +kernel)⟩,
     fun lp lq => ⟨gap 786432000000002 0 17 lp lq (Nat.zero_le _) (by decide +kernel),
                   fun h => gap 786432000000002 2 21 lp lq (by omega) (by decide +kernel)⟩⟩

theorem outside_level18 (rows : List (Nat × Nat)) (m e outside p q : Nat) (residuals : LargeResiduals rows)
    (markedP : (p,0) ∈ rows) (markedQ : (q,0) ∈ rows) (different : p ≠ q)
    (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod) (component : m ≤ e)
    (balance : outside + (rows.map Prod.snd).sum = e) :
    (524289 ≤ p → 524289 ≤ q → e-m+7 ≤ outside ∧ (4 ≤ rows.length → e-m+11 ≤ outside)) ∧
    (786432000000002 ≤ p → 786432000000002 ≤ q → e-m+18 ≤ outside ∧ (4 ≤ rows.length → e-m+22 ≤ outside)) := by
  obtain ⟨order, progression⟩ := level18_deficits rows m p q residuals markedP markedQ different factorization
  have transfer {d : Nat} (h : (rows.map Prod.snd).sum + d ≤ m) : e-m+d ≤ outside := by omega
  exact ⟨fun lp lq => ⟨transfer (order lp lq).1, fun h => transfer ((order lp lq).2 h)⟩,
         fun lp lq => ⟨transfer (progression lp lq).1, fun h => transfer ((progression lp lq).2 h)⟩⟩

end TwoNonDonors

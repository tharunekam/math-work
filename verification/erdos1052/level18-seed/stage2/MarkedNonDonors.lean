import DonorBudget

/-! Product and valuation bounds for an arbitrary number of selected non-donor rows. -/
namespace MarkedNonDonors

open DonorBudget (LargeResiduals)

def ValidMarks (rows : List (Nat × Nat)) (select : Nat × Nat → Bool) (P : Nat) : Prop :=
  ∀ v ∈ rows, select v = true → P ≤ v.1 ∧ v.2 = 0

/-- Use the larger bound P on any k marked rows. Additional marked rows can still use the
ordinary bound 2057, so no assumption that the number of marks equals k is needed. -/
theorem product_bound (rows : List (Nat × Nat)) (select : Nat × Nat → Bool) (P k : Nat)
    (residuals : LargeResiduals rows) (marks : ValidMarks rows select P)
    (enough : k ≤ (rows.filter select).length) :
    P^k * 2057^(rows.length-k) * 53^(rows.map Prod.snd).sum ≤ (rows.map Prod.fst).prod := by
  induction rows generalizing k with
  | nil =>
    have zero : k = 0 := by simpa using enough
    subst k
    simp
  | cons v rest ih =>
    have tail_res : LargeResiduals rest := fun u hu => residuals u (List.mem_cons_of_mem v hu)
    have tail_marks : ValidMarks rest select P := fun u hu => marks u (List.mem_cons_of_mem v hu)
    cases k with
    | zero => simpa using DonorBudget.product_bound (v :: rest) residuals
    | succ j =>
      by_cases selected : select v = true
      · obtain ⟨lower, zero⟩ := marks v (List.mem_cons_self ..) selected
        have count : j ≤ (rest.filter select).length := by
          simpa only [List.filter_cons, if_pos selected, List.length_cons, Nat.succ_le_succ_iff] using enough
        have tail := ih j tail_res tail_marks count
        simp only [List.length_cons, Nat.succ_sub_succ, List.map_cons, List.sum_cons, List.prod_cons,
          zero, Nat.zero_add, Nat.pow_succ P]
        calc
          _ = P * (P^j * 2057^(rest.length-j) * 53^(rest.map Prod.snd).sum) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul lower tail
      · have count : j+1 ≤ (rest.filter select).length := by
          simpa only [List.filter_cons, if_neg selected] using enough
        have room := Nat.le_trans count (List.length_filter_le select rest)
        have len : (v :: rest).length - (j+1) = (rest.length-(j+1)) + 1 := by
          simp only [List.length_cons]
          omega
        have singleton : LargeResiduals [v] := by
          intro u hu
          have eq : u = v := by simpa using hu
          exact eq ▸ residuals v (List.mem_cons_self ..)
        have head : 2057 * 53^v.2 ≤ v.1 := by simpa using DonorBudget.product_bound [v] singleton
        have tail := ih (j+1) tail_res tail_marks count
        rw [len]
        simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add, Nat.pow_one]
        calc
          _ = (2057 * 53^v.2) * (P^(j+1) * 2057^(rest.length-(j+1)) * 53^(rest.map Prod.snd).sum) := by
            rw [Nat.pow_succ P j]
            ac_rfl
          _ ≤ _ := Nat.mul_le_mul head tail

/-- A reusable deficit criterion from a quota of marks and a separate lower bound on the
number of remaining rows. The integer comparison is the only numerical input. -/
theorem component_gap (rows : List (Nat × Nat)) (select : Nat × Nat → Bool) (P k ordinary d m : Nat)
    (residuals : LargeResiduals rows) (marks : ValidMarks rows select P)
    (enough : k ≤ (rows.filter select).length) (remaining : ordinary ≤ rows.length-k)
    (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod)
    (threshold : 53^d + 1 < 2 * P^k * 2057^ordinary) : (rows.map Prod.snd).sum + (d+1) ≤ m := by
  by_cases bound : (rows.map Prod.snd).sum + (d+1) ≤ m
  · exact bound
  · have small := Nat.pow_le_pow_right (show 0 < 53 by decide) (show m ≤ d + (rows.map Prod.snd).sum by omega)
    rw [Nat.pow_add] at small
    have pos : 0 < 53^(rows.map Prod.snd).sum := Nat.pow_pos (by decide)
    have scale := Nat.mul_le_mul_left (2*P^k) (Nat.pow_le_pow_right (show 0 < 2057 by decide) remaining)
    have impossible : 53^m + 1 < 53^m + 1 := calc
      53^m + 1 ≤ (53^d + 1) * 53^(rows.map Prod.snd).sum := by rw [Nat.add_one_mul]; omega
      _ < (2*P^k*2057^ordinary) * 53^(rows.map Prod.snd).sum := Nat.mul_lt_mul_of_pos_right threshold pos
      _ ≤ (2*P^k*2057^(rows.length-k)) * 53^(rows.map Prod.snd).sum := Nat.mul_le_mul_right _ scale
      _ = 2 * (P^k * 2057^(rows.length-k) * 53^(rows.map Prod.snd).sum) := by ac_rfl
      _ ≤ 2 * (rows.map Prod.fst).prod := Nat.mul_le_mul_left 2 (product_bound rows select P k residuals marks enough)
      _ = 53^m + 1 := factorization.symm
    exact False.elim (Nat.lt_irrefl _ impossible)

/-- Three zero rows give deficits 11 or 27. A fourth seed row gives 13 or 29. -/
theorem three_deficits (rows : List (Nat × Nat)) (select : Nat × Nat → Bool) (m : Nat)
    (residuals : LargeResiduals rows) (three : 3 ≤ (rows.filter select).length)
    (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod) :
    (ValidMarks rows select 524289 →
      (rows.map Prod.snd).sum + 11 ≤ m ∧ (4 ≤ rows.length → (rows.map Prod.snd).sum + 13 ≤ m)) ∧
    (ValidMarks rows select 786432000000002 →
      (rows.map Prod.snd).sum + 27 ≤ m ∧ (4 ≤ rows.length → (rows.map Prod.snd).sum + 29 ≤ m)) := by
  have gap (P t d : Nat) (valid : ValidMarks rows select P) (count : t ≤ rows.length-3)
      (cut : 53^d + 1 < 2 * P^3 * 2057^t) :=
    component_gap rows select P 3 t d m residuals valid three count factorization cut
  exact
    ⟨fun h => ⟨gap 524289 0 10 h (Nat.zero_le _) (by decide +kernel),
               fun four => gap 524289 1 12 h (by omega) (by decide +kernel)⟩,
     fun h => ⟨gap 786432000000002 0 26 h (Nat.zero_le _) (by decide +kernel),
               fun four => gap 786432000000002 1 28 h (by omega) (by decide +kernel)⟩⟩

theorem outside_three (rows : List (Nat × Nat)) (select : Nat × Nat → Bool) (m e outside : Nat)
    (residuals : LargeResiduals rows) (three : 3 ≤ (rows.filter select).length)
    (factorization : 53^m + 1 = 2 * (rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    (ValidMarks rows select 524289 → e-m+11 ≤ outside ∧ (4 ≤ rows.length → e-m+13 ≤ outside)) ∧
    (ValidMarks rows select 786432000000002 → e-m+27 ≤ outside ∧ (4 ≤ rows.length → e-m+29 ≤ outside)) := by
  obtain ⟨order, progression⟩ := three_deficits rows select m residuals three factorization
  have transfer {d : Nat} (h : (rows.map Prod.snd).sum + d ≤ m) : e-m+d ≤ outside := by omega
  exact ⟨fun valid => ⟨transfer (order valid).1, fun h => transfer ((order valid).2 h)⟩,
         fun valid => ⟨transfer (progression valid).1, fun h => transfer ((progression valid).2 h)⟩⟩

end MarkedNonDonors

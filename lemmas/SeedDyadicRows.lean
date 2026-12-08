import SeedDyadicCoefficients
import SeedSuffixEstimate
import NonDonorBudget

/-! Dyadic lower bounds in a single sorted suffix and across all rows of a component. -/

namespace SeedDyadicRows

open SeedDyadicCoefficients (rowC complementC)

/-- Keep the sharper coefficient of the first row in the suffix. -/
theorem suffix {v : Nat × Nat} {rest : List (Nat × Nat)} {A k m L : Nat}
    (head : v.2 = k+1) (less : k+1 ≤ m) (dyadic : A%524288 = 1)
    (form : 53^m+1 = 2*A*((v::rest).map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals (v::rest))
    (residue : v.1%524288 = 1) (minimum : ∀ w ∈ v::rest, k+1 ≤ w.2)
    (coefficient : 53^(L+1) ≤ (53*complementC (k+1)-1)*(2*rowC (k+1)-1)*2057^rest.length) :
    k+1 + ((v::rest).map Prod.snd).sum + L ≤ m := by
  have mod_suffix : ∀ w ∈ v::rest, 53^(k+1) ∣ w.1+1 := by
    intro w hw
    obtain ⟨c,hc,f⟩ := residuals w hw
    exact Nat.dvd_trans (Nat.pow_dvd_pow 53 (minimum w hw))
      (SeedValuationSplit.row_bounds (by omega) f).2
  have complement := SeedDyadicCoefficients.complement_bound less form mod_suffix dyadic
  obtain ⟨c,hc,f⟩ := residuals v (List.mem_cons_self ..)
  rw [head] at f
  have first := (SeedDyadicCoefficients.row_bound hc residue f).2
  have tail := DonorBudget.product_bound rest (fun w hw =>
    residuals w (List.mem_cons_of_mem _ hw))
  have lower : 53^(k+1 + ((v::rest).map Prod.snd).sum + L) ≤ 53^m+1 := calc
    _ = 53^(L+1)*(53^k*(53^(k+1)*53^(rest.map Prod.snd).sum)) := by
      simp only [List.map_cons,List.sum_cons,head,← Nat.pow_add]
      congr 1
      omega
    _ ≤ ((53*complementC (k+1)-1)*(2*rowC (k+1)-1)*2057^rest.length)*
        (53^k*(53^(k+1)*53^(rest.map Prod.snd).sum)) := Nat.mul_le_mul_right _ coefficient
    _ = ((53*complementC (k+1)-1)*53^k)*
        (((2*rowC (k+1)-1)*53^(k+1))*(2057^rest.length*53^(rest.map Prod.snd).sum)) := by ac_rfl
    _ ≤ 2*A*((v::rest).map Prod.fst).prod := Nat.mul_le_mul complement (Nat.mul_le_mul first tail)
    _ = _ := form.symm
  have pos : 0 < 53^m := Nat.pow_pos (by decide)
  have strict : 53^(k+1 + ((v::rest).map Prod.snd).sum + L) < 53^(m+1) := by
    rw [Nat.pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 53)).mp strict
  omega

/-- Keep a specified positive row as well as the distinguished zero row in
the scalar budget. The input list can contain repeated factors. -/
theorem row_budget {rows : List (Nat × Nat)} {m p P t : Nat} {v : Nat × Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p)
    (count : t ≤ rows.length-1) (sum_le : (rows.map Prod.snd).sum ≤ m)
    (mem : v ∈ rows) (positive : 0 < v.2) (residue : v.1%524288 = 1) :
    2*P*(2*rowC v.2-1)*2057^(t-1) ≤ 53^(m-(rows.map Prod.snd).sum)+1 := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
  let rest := left++right
  have tail_res : DonorBudget.LargeResiduals rest := by
    intro w hw
    apply residuals w
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have tail_mark : (p,0) ∈ rest := by
    rcases List.mem_append.mp marked with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · have he := congrArg Prod.snd h
        simp only at he
        omega
      · exact List.mem_append_right _ h
  have lengths : t-1 ≤ rest.length-1 := by
    simp only [rest,List.length_append,List.length_cons] at count ⊢
    omega
  have products : ((left ++ v :: right).map Prod.fst).prod = v.1*(rest.map Prod.fst).prod := by
    simp only [rest,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    ac_rfl
  have sums : ((left ++ v :: right).map Prod.snd).sum = v.2+(rest.map Prod.snd).sum := by
    simp only [rest,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  obtain ⟨c,hc,f⟩ := residuals v (List.mem_append_right _ (List.mem_cons_self ..))
  have first := (SeedDyadicCoefficients.row_bound hc residue f).2
  have tail := NonDonorBudget.distinguished_product_bound rest p P tail_res tail_mark lower
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2057) lengths
  let S := ((left ++ v :: right).map Prod.snd).sum
  have budget : (2*P*(2*rowC v.2-1)*2057^(t-1))*53^S ≤ 53^m+1 := calc
    _ ≤ (2*P*(2*rowC v.2-1)*2057^(rest.length-1))*53^S :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powers)
    _ = 2*(((2*rowC v.2-1)*53^v.2)*(P*2057^(rest.length-1)*53^(rest.map Prod.snd).sum)) := by
      dsimp only [S]
      rw [sums, Nat.pow_add]
      ac_rfl
    _ ≤ 2*(v.1*(rest.map Prod.fst).prod) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul first tail)
    _ = _ := (congrArg (2*·) products.symm).trans factorization.symm
  change 2*P*(2*rowC v.2-1)*2057^(t-1) ≤ 53^(m-S)+1
  apply Nat.le_of_mul_le_mul_right (c := 53^S) (by
    calc
      _ ≤ 53^m+1 := budget
      _ ≤ (53^(m-S)+1)*53^S := by
        rw [Nat.add_one_mul, ← Nat.pow_add, Nat.sub_add_cancel sum_le]
        have : 0 < 53^S := Nat.pow_pos (by decide)
        omega)
  exact Nat.pow_pos (by decide)

end SeedDyadicRows


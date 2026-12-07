import TenthModulus

namespace Fleet687.Bonferroni

open Nat Finset

def ninthOrder (j : ℕ) : ℕ := if j=3 ∨ j=4 then 2 else tenthOrder j

theorem ninth_tail_exponents (m : ℕ) (hm : 5 ≤ m) :
    let E := ((range m).erase 0).erase 1
    24*(∑ j ∈ E, (2*ninthOrder j)*2^(m-j)) ≤ 43*2^m := by
  let E := ((range m).erase 0).erase 1
  have three : 3 ∈ E := by simp [E]; omega
  have four : 4 ∈ E := by simp [E]; omega
  have each (j : ℕ) : (2*tenthOrder j)*2^(m-j) =
      (2*ninthOrder j)*2^(m-j) + (if j=3 then 2*2^(m-3) else 0) +
        (if j=4 then 2*2^(m-4) else 0) := by
    by_cases h3 : j=3
    · subst j
      change 6*2^(m-3) = 4*2^(m-3)+2*2^(m-3)+0
      omega
    by_cases h4 : j=4
    · subst j
      change 6*2^(m-4) = 4*2^(m-4)+0+2*2^(m-4)
      omega
    simp [ninthOrder,h3,h4]
  have old : 6*(∑ j ∈ E, (2*tenthOrder j)*2^(m-j)) ≤ 13*2^m :=
    tenth_tail_exponents m (by omega)
  have same : (∑ j ∈ E, (2*tenthOrder j)*2^(m-j)) =
      ∑ j ∈ E, ((2*ninthOrder j)*2^(m-j) + (if j=3 then 2*2^(m-3) else 0) +
        (if j=4 then 2*2^(m-4) else 0)) := sum_congr rfl (fun j _ => each j)
  simp only [sum_add_distrib, sum_ite_eq', three, four, if_true] at same
  have sixteen : (2:ℕ)^m = 16*2^(m-4) := by
    calc _ = 2^((m-4)+4) := congrArg (fun n : ℕ => 2^n) (by omega)
         _ = _ := by rw [pow_add]; ring
  have twice : (2:ℕ)^(m-3) = 2*2^(m-4) := by
    calc _ = 2^((m-4)+1) := congrArg (fun n : ℕ => 2^n) (by omega)
         _ = _ := pow_succ' _ _
  change 24*(∑ j ∈ E, (2*ninthOrder j)*2^(m-j)) ≤ 43*2^m
  omega

theorem ninth_modulus (x m : ℕ) (hm : 5 ≤ m) (cap : ℕ → ℕ)
    (below_x : ∀ j < m, cap j ≤ x)
    (scale : ∀ j < m, cap j ≤ 2^(2^(m-j)))
    (last : blockScale m ≤ (2*x)^2) :
    (2*x*(∏ j ∈ range m, (cap j)^(2*ninthOrder j)))^24 ≤ 2^110*x^206 := by
  let E := ((range m).erase 0).erase 1
  let A := ∑ j ∈ E, (2*ninthOrder j)*2^(m-j)
  let tail := ∏ j ∈ E, (cap j)^(2*ninthOrder j)
  have zero : 0 ∈ range m := mem_range.mpr (by omega)
  have one : 1 ∈ (range m).erase 0 :=
    mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have linear_tail : tail ≤ 2^A := by
    calc
      _ ≤ ∏ j ∈ E, (2 : ℕ)^((2*ninthOrder j)*2^(m-j)) := by
        apply prod_le_prod'
        intro j member
        have within := mem_range.mp (mem_erase.mp (mem_erase.mp member).2).2
        calc
          _ ≤ (2^(2^(m-j)))^(2*ninthOrder j) :=
            Nat.pow_le_pow_left (scale j within) _
          _ = _ := by rw [← pow_mul, Nat.mul_comm (2^(m-j))]
      _ = _ := prod_pow_eq_pow_sum ..
  have power_tail : tail^24 ≤ (blockScale m)^43 := by
    calc
      _ ≤ (2^A)^24 := Nat.pow_le_pow_left linear_tail 24
      _ = 2^(24*A) := by rw [← pow_mul, Nat.mul_comm A]
      _ ≤ 2^(43*2^m) := Nat.pow_le_pow_right (by decide) (ninth_tail_exponents m hm)
      _ = (blockScale m)^43 := by unfold blockScale; rw [← pow_mul, Nat.mul_comm]
  have product_eq : (∏ j ∈ range m, (cap j)^(2*ninthOrder j)) =
      (cap 0)^2*(cap 1)^2*tail := by
    rw [← prod_erase_mul (range m) (fun j => (cap j)^(2*ninthOrder j)) zero,
      ← prod_erase_mul ((range m).erase 0) (fun j => (cap j)^(2*ninthOrder j)) one]
    change (tail*(cap 1)^2)*(cap 0)^2 = (cap 0)^2*(cap 1)^2*tail
    ring
  have first : (cap 0)^2*(cap 1)^2 ≤ x^4 := by
    calc
      _ ≤ x^2*x^2 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (below_x 0 (by omega)) 2)
        (Nat.pow_le_pow_left (below_x 1 (by omega)) 2)
      _ = _ := by ring
  rw [product_eq]
  calc
    _ ≤ (2*x*(x^4*tail))^24 := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right tail first)) 24
    _ = (2^24*x^120)*tail^24 := by ring
    _ ≤ (2^24*x^120)*(blockScale m)^43 := Nat.mul_le_mul_left _ power_tail
    _ ≤ (2^24*x^120)*((2*x)^2)^43 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left last 43)
    _ = _ := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.ninth_tail_exponents
#print axioms Fleet687.Bonferroni.ninth_modulus

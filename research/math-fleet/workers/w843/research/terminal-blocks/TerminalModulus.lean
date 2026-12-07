import TerminalRanks

namespace Fleet687.Bonferroni

open Nat Finset

private def tailIndices (m : ℕ) := ((range m).erase 0).erase 1

private def baseTail (m : ℕ) (cap : ℕ → ℕ) :=
  ∏ j ∈ tailIndices m, (cap j)^(2*ninthOrder j)

private theorem tail_le (m : ℕ) (hm : 5 ≤ m) (cap : ℕ → ℕ)
    (scale : ∀ j < m, cap j ≤ 2^(2^(m-j))) :
    (baseTail m cap)^24 ≤ (blockScale m)^43 := by
  let E := tailIndices m
  let A := ∑ j ∈ E, (2*ninthOrder j)*2^(m-j)
  let tail := baseTail m cap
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
  exact power_tail

private theorem first_caps (m : ℕ) (hm : 5 ≤ m) (cap : ℕ → ℕ)
    (scale : ∀ j < m, cap j ≤ 2^(2^(m-j))) :
    (cap 1)^2 ≤ blockScale m ∧ (cap 2)^4 ≤ blockScale m := by
  have one : (2:ℕ)^m = 2^(m-1)*2 := by
    simpa only [pow_succ] using congrArg (fun i : ℕ => 2^i) (show m=(m-1)+1 by omega)
  have two : (2:ℕ)^m = 2^(m-2)*4 := by
    calc _ = 2^((m-2)+2) := congrArg (fun i : ℕ => 2^i) (by omega)
         _ = _ := by rw [pow_add]; ring
  constructor
  · calc _ ≤ (2^(2^(m-1)))^2 := Nat.pow_le_pow_left (scale 1 (by omega)) _
         _ = _ := by unfold blockScale; rw [← pow_mul,← one]
  · calc _ ≤ (2^(2^(m-2)))^4 := Nat.pow_le_pow_left (scale 2 (by omega)) _
         _ = _ := by unfold blockScale; rw [← pow_mul,← two]

private theorem factor_blocks (m : ℕ) (hm : 5 ≤ m) (cap : ℕ → ℕ) (mode : TerminalMode) :
    (∏ j ∈ range m, (cap j)^(2*terminalOrder mode j)) =
      (cap 0)^(2*terminalOrder mode 0) * (cap 1)^2 *
      (if mode=.middle then (cap 2)^2 else 1) * baseTail m cap := by
  let E := tailIndices m
  let fn := fun j : ℕ => (cap j)^(2*terminalOrder mode j)
  let gn := fun j : ℕ => (cap j)^(2*ninthOrder j)
  have zero : 0∈range m := mem_range.mpr (by omega)
  have one : 1∈(range m).erase 0 := mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have two : 2∈E := by simp [E,tailIndices]; omega
  have common : (∏ j ∈ E.erase 2, fn j) = ∏ j ∈ E.erase 2, gn j := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨h2,member⟩ := mem_erase.mp hj
    have h0 : j≠0 := (mem_erase.mp (mem_erase.mp member).2).1
    simp only [fn,gn,terminalOrder,h0,h2,false_and,if_false]
  change (∏ j ∈ range m, fn j) = _
  rw [← prod_erase_mul (range m) fn zero,← prod_erase_mul ((range m).erase 0) fn one]
  change ((∏ j ∈ E, fn j)*fn 1)*fn 0 = _ * (∏ j ∈ E, gn j)
  rw [← prod_erase_mul E fn two,← prod_erase_mul E gn two,common]
  cases mode <;> simp only [fn,gn,terminalOrder,ninthOrder,tenthOrder] <;>
    norm_num <;> ring

/-- The same unmodified interior catalogue works at all three last-block orders. -/
theorem terminal_moduli (x m : ℕ) (hm : 12 ≤ m) (cap : ℕ → ℕ)
    (below : ∀ j < m, cap j ≤ x) (scale : ∀ j < m, cap j ≤ 2^(2^(m-j)))
    (last : blockScale m ≤ (2*x)^2) :
    let D := fun mode => 2*x*(∏ j ∈ range m,(cap j)^(2*terminalOrder mode j))
    let B := blockScale m
    (D .full)^24 ≤ 2^24*x^72*B^67 ∧
    (D .middle)^24 ≤ 2^24*x^24*B^79 ∧
    (D .high)^24 ≤ 2^110*x^158 := by
  let T := baseTail m cap
  let B := blockScale m
  have a : T^24 ≤ B^43 := tail_le m (by omega) cap scale
  have ⟨b,c⟩ := first_caps m (by omega) cap scale
  have j0 := Nat.pow_le_pow_left (below 0 (by omega)) 2
  have j1 := Nat.pow_le_pow_left (below 1 (by omega)) 2
  change (2*x*(∏ j ∈ range m,(cap j)^(2*terminalOrder .full j)))^24 ≤ _ ∧
    (2*x*(∏ j ∈ range m,(cap j)^(2*terminalOrder .middle j)))^24 ≤ _ ∧
    (2*x*(∏ j ∈ range m,(cap j)^(2*terminalOrder .high j)))^24 ≤ _
  rw [factor_blocks m (by omega) cap .full,factor_blocks m (by omega) cap .middle,
    factor_blocks m (by omega) cap .high]
  change (2*x*((cap 0)^2*(cap 1)^2*1*T))^24 ≤ 2^24*x^72*B^67 ∧
    (2*x*((cap 0)^0*(cap 1)^2*(cap 2)^2*T))^24 ≤ 2^24*x^24*B^79 ∧
    (2*x*((cap 0)^0*(cap 1)^2*1*T))^24 ≤ 2^110*x^158
  constructor
  · calc
      _ ≤ (2*x*(x^2*B*1*T))^24 := by gcongr
      _ = (2^24*x^72*B^24)*T^24 := by ring
      _ ≤ (2^24*x^72*B^24)*B^43 := Nat.mul_le_mul_left _ a
      _ = _ := by ring
  constructor
  · calc
      _ ≤ (2*x*(1*B*(cap 2)^2*T))^24 := by simp only [pow_zero]; gcongr
      _ = (2^24*x^24*B^24)*((cap 2)^4)^12*T^24 := by ring
      _ ≤ (2^24*x^24*B^24)*B^12*B^43 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 12)) a
      _ = _ := by ring
  · calc
      _ ≤ (2*x*(1*x^2*1*T))^24 := by simp only [pow_zero]; gcongr
      _ = (2^24*x^72)*T^24 := by ring
      _ ≤ (2^24*x^72)*B^43 := Nat.mul_le_mul_left _ a
      _ ≤ (2^24*x^72)*((2*x)^2)^43 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left last 43)
      _ = _ := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.terminal_moduli

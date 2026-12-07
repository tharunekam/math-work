import BlockPaired
import BlockWindow
import BlockCanonical

/-! Keep the actual cutoff in the two largest prime blocks. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem paired_exponent_identity (m : ℕ) :
    (∑ j ∈ range m, (5+j)*2^(m-j)) + 2*(m+6) = 12*2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have doubled : (∑ j ∈ range m, (5+j)*2^((m+1)-j)) =
        2 * ∑ j ∈ range m, (5+j)*2^(m-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j member
      have inside := mem_range.mp member
      rw [show (m+1)-j=(m-j)+1 by omega, pow_succ]
      ring
    rw [sum_range_succ, doubled, show (m+1)-m=1 by omega, pow_one, pow_succ]
    omega

/-- The first two capped blocks and the remaining powers contribute at most
two times x^5 times (2x)^5 times the fourth power of the final scale. -/
theorem two_capped_order_moduli (x m : ℕ) (hx : 2 ≤ x) (hm : 2 ≤ m)
    (second_cap : blockScale (m-1) ≤ 2*x)
    (separate : ∀ j < m,
      Disjoint (accumulated 2 (reversedScaleBlock x m) pairedOrder j).carrier
        (reversedScaleBlock x m j)) :
    ∀ T ∈ (accumulated 2 (reversedScaleBlock x m) pairedOrder m).core ∪
      (accumulated 2 (reversedScaleBlock x m) pairedOrder m).extra,
      (∏ p ∈ T, p) ≤ 2*(x^5*(2*x)^5*(blockScale m)^4) := by
  let cap (j : ℕ) := if j=0 then x else if j=1 then 2*x else 2^(2^(m-j))
  let E := ((range m).erase 0).erase 1
  have zero : 0 ∈ range m := mem_range.mpr (by omega)
  have one : 1 ∈ (range m).erase 0 := by
    exact mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have size (j : ℕ) (hj : j < m) (p : ℕ)
      (hp : p ∈ reversedScaleBlock x m j) : p ≤ cap j := by
    have data := mem_scaleBlock.mp hp
    by_cases first : j=0
    · simpa only [cap, if_pos first] using data.2.2.2
    · by_cases second : j=1
      · have high : p ≤ blockScale (m-1) := by
          have raw := data.2.2.1
          simpa only [second, show m-1-1+1=m-1 by omega] using raw
        simpa only [cap, if_neg first, if_pos second] using high.trans second_cap
      · have high := data.2.2.1
        change p ≤ 2^(2^((m-1-j)+1)) at high
        simpa only [cap, if_neg first, if_neg second,
          show m-1-j+1=m-j by omega] using high
  have key : (∑ j ∈ E, (5+j)*2^(m-j)) ≤ 4*2^m := by
    have all := paired_exponent_identity m
    have restore_zero := sum_erase_add (range m) (fun j => (5+j)*2^(m-j)) zero
    have restore_one := sum_erase_add ((range m).erase 0)
      (fun j => (5+j)*2^(m-j)) one
    change (∑ j ∈ (range m).erase 0, (5+j)*2^(m-j)) + 5*2^m =
      (∑ j ∈ range m, (5+j)*2^(m-j)) at restore_zero
    change (∑ j ∈ E, (5+j)*2^(m-j)) + 6*2^(m-1) =
      (∑ j ∈ (range m).erase 0, (5+j)*2^(m-j)) at restore_one
    have power : (2 : ℕ)^m = 2*2^(m-1) := by
      calc
        _ = 2^((m-1)+1) := congrArg (fun n : ℕ => 2^n) (by omega)
        _ = _ := pow_succ' _ _
    have first_tail : 6*(2 : ℕ)^(m-1) = 3*2^m := by
      rw [power]
      ring
    rw [first_tail] at restore_one
    omega
  have tail_bound :
      (∏ j ∈ E, (cap j)^(2*pairedOrder j+1)) ≤ (blockScale m)^4 := by
    calc
      _ ≤ ∏ j ∈ E, (2 : ℕ)^((5+j)*2^(m-j)) := by
        apply prod_le_prod'
        intro j member
        have not_one := (mem_erase.mp member).1
        have not_zero := (mem_erase.mp (mem_erase.mp member).2).1
        rw [show cap j = 2^(2^(m-j)) by simp [cap, not_zero, not_one], ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have rank : 2*pairedOrder j+1 ≤ 5+j := by
          dsimp [pairedOrder]
          omega
        simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (2^(m-j)) rank
      _ = 2^(∑ j ∈ E, (5+j)*2^(m-j)) := prod_pow_eq_pow_sum ..
      _ ≤ 2^(4*2^m) := Nat.pow_le_pow_right (by decide) key
      _ = (blockScale m)^4 := by
        unfold blockScale
        rw [← pow_mul, Nat.mul_comm]
  have total : (∏ j ∈ range m, (cap j)^(2*pairedOrder j+1)) ≤
      x^5*(2*x)^5*(blockScale m)^4 := by
    calc
      _ = (x^5*(2*x)^5) * ∏ j ∈ E, (cap j)^(2*pairedOrder j+1) := by
        rw [← prod_erase_mul (range m) (fun j => (cap j)^(2*pairedOrder j+1)) zero,
          ← prod_erase_mul ((range m).erase 0)
            (fun j => (cap j)^(2*pairedOrder j+1)) one]
        have at_zero : (cap 0)^(2*pairedOrder 0+1) = x^5 := by
          norm_num [cap, pairedOrder]
        have at_one : (cap 1)^(2*pairedOrder 1+1) = (2*x)^5 := by
          norm_num [cap, pairedOrder]
        rw [at_zero, at_one]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail_bound
  have base (j : ℕ) (_hj : j < m) : 1 ≤ cap j := by
    dsimp only [cap]
    split
    · omega
    · split
      · omega
      · have positive : 0 < (2 : ℕ)^(2^(m-j)) := by positivity
        omega
  intro T member
  exact (accumulated_modulus 2 (reversedScaleBlock x m) pairedOrder cap m (by decide)
    base size separate T member).trans (Nat.mul_le_mul_left 2 total)

/-- The canonical cutoff has at least two blocks, and its second endpoint is at most 2x. -/
theorem canonical_second_block (x : ℕ) (hx : 2 ≤ x) :
    let m := (x.log2+1).log2+1
    2 ≤ m ∧ blockScale (m-1) ≤ 2*x := by
  let m := (x.log2+1).log2+1
  have log_positive : 0 < x.log2 := by
    by_contra fail
    have zero : x.log2=0 := by omega
    have upper : x < 2^(x.log2+1) := Nat.lt_log2_self
    rw [zero] at upper
    norm_num at upper
    omega
  have at_least_two : 2 ≤ m := by
    by_contra fail
    have zero : (x.log2+1).log2=0 := by dsimp [m] at fail; omega
    have upper : x.log2+1 < 2^((x.log2+1).log2+1) := Nat.lt_log2_self
    rw [zero] at upper
    norm_num at upper
    omega
  have middle : (2 : ℕ)^(m-1) ≤ x.log2+1 := by
    simpa [m] using
      Nat.log2_self_le (show 0 < x.log2+1 by omega)
  refine ⟨at_least_two, ?_⟩
  calc
    blockScale (m-1) = 2^(2^(m-1)) := rfl
    _ ≤ 2^(x.log2+1) := Nat.pow_le_pow_right (by decide) middle
    _ = 2*2^x.log2 := pow_succ' _ _
    _ ≤ 2*x := Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))

/-- An explicit nineteenth-power bound for the canonical Jacobsthal quantity. -/
theorem Y_polynomial_19 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^18*x^19 := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have second := canonical_second_block x hx
  have data := scale_setup x m pairedOrder hx window.1
  let D := 2*(x^5*(2*x)^5*(blockScale m)^4)
  let H := 16*x*D+1
  have moments := paired_block_moments x m
  have strict : Erdos687.Y x < H := by
    apply Y_lt_of_block_fraction (x := x) (H := H) (D := D) 16 (by decide) (by omega)
      2 m (reversedScaleBlock x m) pairedOrder data.1 data.2
      (two_capped_order_moduli x m hx second.1 second.2 data.1)
      moments.1 _ (by dsimp [H]; omega)
    convert moments.2 using 1 <;> norm_num
  have endpoint_bound : Erdos687.Y x ≤ 16*x*(2*(x^5*(2*x)^5*(blockScale m)^4)) :=
    Nat.le_of_lt_succ strict
  calc
    _ ≤ 16*x*(2*(x^5*(2*x)^5*(blockScale m)^4)) := endpoint_bound
    _ ≤ 16*x*(2*(x^5*(2*x)^5*((2*x)^2)^4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left window.2 4)))
    _ = 2^18*x^19 := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.paired_exponent_identity
#print axioms Fleet687.Bonferroni.two_capped_order_moduli
#print axioms Fleet687.Bonferroni.canonical_second_block
#print axioms Fleet687.Bonferroni.Y_polynomial_19

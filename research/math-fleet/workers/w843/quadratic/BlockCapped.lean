import BlockImproved

/-! Keep the actual prime cutoff in the largest block to sharpen the polynomial bound. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem capped_order_moduli (x m a : ℕ) (hx : 2 ≤ x) (hm : 0 < m)
    (separate : ∀ j < m, Disjoint (accumulated 2 (reversedScaleBlock x m) (fun j => a+j) j).carrier
      (reversedScaleBlock x m j)) :
    ∀ T ∈ (accumulated 2 (reversedScaleBlock x m) (fun j => a+j) m).core ∪
      (accumulated 2 (reversedScaleBlock x m) (fun j => a+j) m).extra,
      (∏ p ∈ T, p) ≤ 2*(x^(2*a+1)*(blockScale m)^(2*a+5)) := by
  let cap (j : ℕ) := if j=0 then x else 2^(2^(m-j))
  let E := (range m).erase 0
  have zero : 0 ∈ range m := mem_range.mpr hm
  have size (j : ℕ) (hj : j < m) (p : ℕ) (hp : p ∈ reversedScaleBlock x m j) : p ≤ cap j := by
    have data := mem_scaleBlock.mp hp
    by_cases first : j=0
    · simpa only [cap, if_pos first] using data.2.2.2
    · have high := data.2.2.1
      change p ≤ 2^(2^((m-1-j)+1)) at high
      simpa only [cap, if_neg first, show m-1-j+1=m-j by omega] using high
  have key : (∑ j ∈ E, (2*a+1+2*j)*2^(m-j)) ≤ (2*a+5)*2^m := by
    have all := general_block_exponents a m
    have restored := Finset.sum_erase_add (range m) (fun j => (2*a+1+2*j)*2^(m-j)) zero
    change (∑ j ∈ E, (2*a+1+2*j)*2^(m-j))+(2*a+1+2*0)*2^(m-0) =
      (∑ j ∈ range m, (2*a+1+2*j)*2^(m-j)) at restored
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at restored
    rw [show (4*a+6)*2^m = (2*a+1)*2^m + (2*a+5)*2^m by ring] at all
    omega
  have tail : (∏ j ∈ E, (cap j)^(2*(a+j)+1)) ≤ (blockScale m)^(2*a+5) := by
    calc
      _ = ∏ j ∈ E, (2 : ℕ)^((2*a+1+2*j)*2^(m-j)) := by
        apply prod_congr rfl
        intro j hj
        have nz := (mem_erase.mp hj).1
        rw [show cap j = 2^(2^(m-j)) by simp [cap,nz], ← pow_mul,
          show 2*(a+j)+1=2*a+1+2*j by omega, Nat.mul_comm]
      _ = 2^(∑ j ∈ E, (2*a+1+2*j)*2^(m-j)) := Finset.prod_pow_eq_pow_sum ..
      _ ≤ 2^((2*a+5)*2^m) := Nat.pow_le_pow_right (by decide) key
      _ = (blockScale m)^(2*a+5) := by unfold blockScale; rw [← pow_mul, Nat.mul_comm]
  have total : (∏ j ∈ range m, (cap j)^(2*(a+j)+1)) ≤ x^(2*a+1)*(blockScale m)^(2*a+5) := by
    rw [← Finset.prod_erase_mul (range m) (fun j => (cap j)^(2*(a+j)+1)) zero]
    change (∏ j ∈ E, (cap j)^(2*(a+j)+1)) * (cap 0)^(2*(a+0)+1) ≤ _
    have atZero : (cap 0)^(2*(a+0)+1) = x^(2*a+1) := by simp [cap]
    rw [atZero, Nat.mul_comm _ (x^(2*a+1))]
    exact Nat.mul_le_mul_left _ tail
  have base (j : ℕ) (_hj : j < m) : 1 ≤ cap j := by
    dsimp only [cap]
    split
    · omega
    · have positive : 0 < (2 : ℕ)^(2^(m-j)) := by positivity
      omega
  intro T hT
  exact (accumulated_modulus 2 (reversedScaleBlock x m) (fun j => a+j) cap m (by decide)
    base size separate T hT).trans (Nat.mul_le_mul_left 2 total)

/-- The largest dyadic block consists of primes at most x itself. Keeping this
bound removes eleven powers of x from the coarser degree-53 estimate. -/
theorem Y_polynomial_42 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^32*x^42 := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have data := scale_setup x m shortOrder hx window.1
  let D := 2*(x^11*(blockScale m)^15)
  let H := 2*x*D+1
  have moments := short_order_moments x m
  have strict : Erdos687.Y x < H := Y_lt_of_accumulated (x := x) (H := H) (D := D) (by omega)
    2 m (reversedScaleBlock x m) shortOrder data.1 data.2 (capped_order_moduli x m 5 hx (by dsimp [m]; omega) data.1)
      moments.1 moments.2 (by dsimp [H]; omega)
  have endpoint_bound : Erdos687.Y x ≤ 2*x*(2*(x^11*(blockScale m)^15)) := Nat.le_of_lt_succ strict
  calc
    _ ≤ 2*x*(2*(x^11*(blockScale m)^15)) := endpoint_bound
    _ ≤ 2*x*(2*(x^11*((2*x)^2)^15)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left window.2 15)))
    _ = 2^32*x^42 := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.capped_order_moduli
#print axioms Fleet687.Bonferroni.Y_polynomial_42

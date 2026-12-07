import TenthBudget
import BlockFifteen

/-! Explicit tenth-power upper bound for the canonical Jacobsthal covering function. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- The three large outer blocks permit rank two beyond the dyadic threshold. -/
theorem Y_tenth_of_large (x : ℕ) (large : 2^512 < x) : Erdos687.Y x ≤ 2^14*x^10 := by
  have hx : 2 ≤ x := by omega
  let m := (x.log2+1).log2+1
  let Q := reversedScaleBlock x m
  let cap (j : ℕ) := min x (2^(2^(m-j)))
  let base := ∏ j ∈ range m, (cap j)^(2*tenthOrder j)
  let D := 2*x*base
  have window := canonical_block_window x hx
  have ten : 10 ≤ m := by
    by_contra! small
    have scale : blockScale m ≤ blockScale 9 := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 9))
    have impossible : x ≤ 2^512 := window.1.trans scale
    exact (not_le_of_gt large) impossible
  have setup := scale_setup x m tenthOrder hx window.1
  have caps (j : ℕ) (_hj : j < m) : 1 ≤ cap j ∧ cap j ≤ x := by
    have power : 0 < (2 : ℕ)^(2^(m-j)) := by positivity
    exact ⟨le_min (by omega) (by omega), min_le_left ..⟩
  have size (j : ℕ) (hj : j < m) (p : ℕ) (member : p ∈ Q j) : p ≤ cap j := by
    have facts := mem_scaleBlock.mp member
    apply le_min facts.2.2.2
    have high := facts.2.2.1
    change p ≤ 2^(2^((m-1-j)+1)) at high
    simpa only [show m-1-j+1=m-j by omega] using high
  have one := accumulated_one_extra 2 x Q tenthOrder cap m (by decide) caps size setup.1
  have moduli : ∀ T ∈ (accumulated 2 Q tenthOrder m).core ∪
      (accumulated 2 Q tenthOrder m).extra, (∏ p ∈ T, p) ≤ D := by
    intro T membership
    have bounded : (∏ p ∈ T, p) ≤ (2*base)*x := by
      rcases mem_union.mp membership with core | extra
      · calc
          _ ≤ 2*base := one.1 T core
          _ = (2*base)*1 := by ring
          _ ≤ (2*base)*x := Nat.mul_le_mul_left _ (by omega)
      · exact one.2 T extra
    calc
      _ ≤ (2*base)*x := bounded
      _ = D := by dsimp [D]; ring
  have d_sixth : D^6 ≤ 2^32*x^56 :=
    tenth_sixth_modulus x m (by omega) cap (fun j h => (caps j h).2)
      (fun j _ => min_le_right ..) window.2
  have moments := tenth_block_moments x m ten
  have margin := tenth_power_window_margin (x := (x:ℝ)) (D := (D:ℝ)) (q := fullPrimeDensity x)
    (by exact_mod_cast (show 1 ≤ x by omega)) (full_density_nonneg x)
    (full_density_square x hx) (by exact_mod_cast d_sixth)
  have strict : Erdos687.Y x < 2^14*x^10 := by
    apply Y_lt_of_block_density (x := x) (D := D) 100 (by decide) 2 m Q tenthOrder
      setup.1 setup.2 moduli moments.1 _ _
    · convert moments.2 using 1 <;> norm_num
    · push_cast
      exact margin
  exact strict.le

/-- A single explicit constant valid down to cutoff two. -/
theorem Y_polynomial_10 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^2575*x^10 := by
  by_cases large : 2^512 < x
  · exact (Y_tenth_of_large x large).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by decide : 14 ≤ 2575)))
  · have small : x ≤ 2^512 := by omega
    calc
      _ ≤ 2^15*x^15 := Y_polynomial_15 x hx
      _ = (2^15*x^5)*x^10 := by ring
      _ ≤ (2^15*(2^512)^5)*x^10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 5))
      _ = 2^2575*x^10 := congrArg (fun a : ℕ => a*x^10) (by decide : 2^15*(2^512)^5=2^2575)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_tenth_of_large
#print axioms Fleet687.Bonferroni.Y_polynomial_10

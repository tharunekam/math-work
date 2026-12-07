import NinthBudget
import BlockTenth
import SixthWheel

/-! Explicit ninth-power upper bound for the canonical Jacobsthal covering function. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- The five large outer blocks permit truncation at ranks two and four. -/
theorem Y_ninth_of_density (x : ℕ) (large : 2^2048 < x)
    (density : 1 ≤ 108*(x:ℝ)*(fullPrimeDensity x)^3) : Erdos687.Y x ≤ 2^16*x^9 := by
  have hx : 2 ≤ x := by omega
  let m := (x.log2+1).log2+1
  let Q := reversedScaleBlock x m
  let cap (j : ℕ) := min x (2^(2^(m-j)))
  let base := ∏ j ∈ range m, (cap j)^(2*ninthOrder j)
  let D := 2*x*base
  have window := canonical_block_window x hx
  have twelve : 12 ≤ m := by
    by_contra! small
    have scale : blockScale m ≤ blockScale 11 := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 11))
    have impossible : x ≤ 2^2048 := window.1.trans scale
    exact (not_le_of_gt large) impossible
  have setup := scale_setup x m ninthOrder hx window.1
  have caps (j : ℕ) (_hj : j < m) : 1 ≤ cap j ∧ cap j ≤ x := by
    have power : 0 < (2 : ℕ)^(2^(m-j)) := by positivity
    exact ⟨le_min (by omega) (by omega), min_le_left ..⟩
  have size (j : ℕ) (hj : j < m) (p : ℕ) (member : p ∈ Q j) : p ≤ cap j := by
    have facts := mem_scaleBlock.mp member
    apply le_min facts.2.2.2
    have high := facts.2.2.1
    change p ≤ 2^(2^((m-1-j)+1)) at high
    simpa only [show m-1-j+1=m-j by omega] using high
  have one := accumulated_one_extra 2 x Q ninthOrder cap m (by decide) caps size setup.1
  have moduli : ∀ T ∈ (accumulated 2 Q ninthOrder m).core ∪
      (accumulated 2 Q ninthOrder m).extra, (∏ p ∈ T, p) ≤ D := by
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
  have d_power : D^24 ≤ 2^110*x^206 :=
    ninth_modulus x m (by omega) cap (fun j h => (caps j h).2)
      (fun j _ => min_le_right ..) window.2
  have moments := ninth_block_moments x m twelve
  have margin := ninth_window_margin (x := (x:ℝ)) (D := (D:ℝ)) (q := fullPrimeDensity x)
    (by exact_mod_cast (show 1 ≤ x by omega)) (full_density_nonneg x)
    density (by exact_mod_cast d_power)
  have strict : Erdos687.Y x < 2^16*x^9 := by
    apply Y_lt_of_block_density (x := x) (D := D) 512 (by decide) 2 m Q ninthOrder
      setup.1 setup.2 moduli moments.1 _ _
    · convert moments.2 using 1 <;> norm_num
    · push_cast
      exact margin
  exact strict.le

/-- Uniform ninth-power conclusion assuming only the stated cubic density estimate. -/
theorem Y_ninth_of_cubic_density (x : ℕ) (hx : 2 ≤ x)
    (density : 1 ≤ 108*(x:ℝ)*(fullPrimeDensity x)^3) : Erdos687.Y x ≤ 2^3087*x^9 := by
  by_cases large : 2^2048 < x
  · exact (Y_ninth_of_density x large density).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by decide : 16 ≤ 3087)))
  by_cases medium : 2^512 < x
  · have high : x ≤ 2^2048 := by omega
    calc
      _ ≤ 2^14*x^10 := Y_tenth_of_large x medium
      _ = (2^14*x)*x^9 := by ring
      _ ≤ (2^14*2^2048)*x^9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ ≤ 2^3087*x^9 := Nat.mul_le_mul_right _ (by decide)
  · have small : x ≤ 2^512 := by omega
    calc
      _ ≤ 2^15*x^15 := Y_polynomial_15 x hx
      _ = (2^15*x^6)*x^9 := by ring
      _ ≤ (2^15*(2^512)^6)*x^9 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 6))
      _ = 2^3087*x^9 := congrArg (fun a : ℕ => a*x^9) (by decide : 2^15*(2^512)^6=2^3087)

/-- The canonical Jacobsthal covering length obeys an explicit ninth-power bound. -/
theorem Y_polynomial_9 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^3087*x^9 :=
  Y_ninth_of_cubic_density x hx (full_density_cube x hx)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_ninth_of_density
#print axioms Fleet687.Bonferroni.Y_ninth_of_cubic_density

#print axioms Fleet687.Bonferroni.Y_polynomial_9

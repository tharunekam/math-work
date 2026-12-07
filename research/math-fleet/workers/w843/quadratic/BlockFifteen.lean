import BlockActualDensity
import BlockSingleExtra
import BlockCubeModulus
import BlockWindowMargins

/-! Explicit polynomial upper bound for the canonical Jacobsthal covering function. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- Every cutoff at least two has canonical covering length below the stated fifteenth power. -/
theorem Y_polynomial_15 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^15*x^15 := by
  let m := (x.log2+1).log2+1
  let Q := reversedScaleBlock x m
  let cap (j : ℕ) := min x (2^(2^(m-j)))
  let base := ∏ j ∈ range m, (cap j)^(2*shiftedOrder j)
  let D := 2*x*base
  have window := canonical_block_window x hx
  have two := (canonical_second_block x hx).1
  have setup := scale_setup x m shiftedOrder hx window.1
  have caps (j : ℕ) (_hj : j < m) : 1 ≤ cap j ∧ cap j ≤ x := by
    have power : 0 < (2 : ℕ)^(2^(m-j)) := by positivity
    exact ⟨le_min (by omega) (by omega), min_le_left ..⟩
  have size (j : ℕ) (hj : j < m) (p : ℕ) (member : p ∈ Q j) : p ≤ cap j := by
    have facts := mem_scaleBlock.mp member
    apply le_min facts.2.2.2
    have high := facts.2.2.1
    change p ≤ 2^(2^((m-1-j)+1)) at high
    simpa only [show m-1-j+1=m-j by omega] using high
  have one := accumulated_one_extra 2 x Q shiftedOrder cap m (by decide) caps size setup.1
  have moduli : ∀ T ∈ (accumulated 2 Q shiftedOrder m).core ∪
      (accumulated 2 Q shiftedOrder m).extra, (∏ p ∈ T, p) ≤ D := by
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
  have d_cube : D^3 ≤ 2^19*x^43 :=
    shifted_cubed_modulus x m two cap (fun j h => (caps j h).2)
      (fun j _ => min_le_right ..) window.2
  have moments := shifted_block_moments x m
  have margin := fifteenth_survivor_margin (x : ℝ) (D : ℝ) (fullPrimeDensity x)
    (by exact_mod_cast hx) (Nat.cast_nonneg D) (full_density_nonneg x)
    (full_density_square x hx) (by exact_mod_cast d_cube)
  have strict : Erdos687.Y x < 2^15*x^15 := by
    apply Y_lt_of_block_density (x := x) (D := D) 128 (by decide) 2 m Q shiftedOrder
      setup.1 setup.2 moduli moments.1 _ _
    · convert moments.2 using 1 <;> norm_num
    · push_cast
      exact margin
  exact strict.le

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_polynomial_15

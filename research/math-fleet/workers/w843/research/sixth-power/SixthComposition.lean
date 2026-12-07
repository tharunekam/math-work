import SixthArithmetic
import SixthBudget
import SeventhComposition

/-! A uniform polynomial estimate using the actual last prime-block endpoint. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem Y_sixth_of_large (x : ℕ) (large : 2^65536 < x) : Erdos687.Y x ≤ 2^18*x^6 := by
  have hx : 2 ≤ x := by omega
  let m := (x.log2+1).log2+1
  let Q := reversedScaleBlock x m
  let cap (j : ℕ) := min x (2^(2^(m-j)))
  let base := fun mode => ∏ j ∈ range m, (cap j)^(2*sixthOrder mode j)
  let D := fun mode => 2*x*base mode
  let B := blockScale m
  let a := 2^(m-1)
  have window := canonical_block_window x hx
  have seventeen : 17 ≤ m := by
    by_contra! small
    have scale : blockScale m ≤ blockScale 16 := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 16))
    have impossible : x ≤ 2^65536 := window.1.trans scale
    exact (not_le_of_gt large) impossible
  have caps (j : ℕ) (_hj : j < m) : 1 ≤ cap j ∧ cap j ≤ x := by
    have power : 0 < (2 : ℕ)^(2^(m-j)) := by positivity
    exact ⟨le_min (by omega) (by omega), min_le_left ..⟩
  have size (j : ℕ) (hj : j < m) (p : ℕ) (member : p ∈ Q j) : p ≤ cap j := by
    have facts := mem_scaleBlock.mp member
    apply le_min facts.2.2.2
    have high := facts.2.2.1
    change p ≤ 2^(2^((m-1-j)+1)) at high
    simpa only [show m-1-j+1=m-j by omega] using high
  have modulus (mode : TerminalMode) : (D mode)^384 ≤ 2^384*x^384*B^(sixthCoefficient mode) :=
    sixth_modulus mode x m (by omega) cap (fun j _ => min_le_right ..)
  have density := full_density_cube x hx
  have real_x : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have finish (mode : TerminalMode)
      (outside : (∑ p ∈ Q 0, (p:ℝ)⁻¹) ≤ sixthOuter mode)
      (margin : (D mode:ℝ) < (2^18*(x:ℝ)^6)*fullPrimeDensity x/512) :
      Erdos687.Y x ≤ 2^18*x^6 := by
    have setup := scale_setup x m (sixthOrder mode) hx window.1
    have one := accumulated_one_extra 2 x Q (sixthOrder mode) cap m (by decide) caps size setup.1
    have moduli : ∀ T ∈ (accumulated 2 Q (sixthOrder mode) m).core ∪
        (accumulated 2 Q (sixthOrder mode) m).extra, (∏ p ∈ T, p) ≤ D mode := by
      intro T membership
      have bounded : (∏ p ∈ T, p) ≤ (2*(base mode))*x := by
        rcases mem_union.mp membership with core | extra
        · calc
            _ ≤ 2*(base mode) := one.1 T core
            _ = (2*(base mode))*1 := by ring
            _ ≤ (2*(base mode))*x := Nat.mul_le_mul_left _ (by omega)
        · exact one.2 T extra
      calc
        _ ≤ (2*(base mode))*x := bounded
        _ = D mode := by dsimp [D]; ring
    have moments := sixth_moments x m seventeen mode outside
    have strict : Erdos687.Y x < 2^18*x^6 := by
      apply Y_lt_of_block_density (x := x) (D := D mode) 512 (by decide) 2 m Q (sixthOrder mode)
        setup.1 setup.2 moduli moments.1 _ _
      · convert moments.2 using 1 <;> norm_num
      · push_cast
        exact margin
    exact strict.le
  have order : 2048 ≤ a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 11 ≤ m-1 by omega)
  have end_square : B = (2^a)^2 := by
    have e : (2:ℕ)^m = 2^(m-1)*2 := by
      simpa only [pow_succ] using congrArg (fun i : ℕ => 2^i) (show m=(m-1)+1 by omega)
    change 2^(2^m) = (2^(2^(m-1)))^2
    rw [← pow_mul,e]
  have cut_mass : (∑ p ∈ Q 0, (p:ℝ)⁻¹) ≤
      ∑ p ∈ (Ioc (2^a) x).filter Nat.Prime, (p:ℝ)⁻¹ := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have data := mem_scaleBlock.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨data.2.1,data.2.2.2⟩,data.1⟩
    · intro p _ _
      positivity
  have scale_x : x ≤ 2*x := by omega
  by_cases small : B^10 ≤ (2*x)^11
  · have bound := sixth_small_modulus x B (D .full) small (modulus .full)
    apply finish .full (sixth_scale_mass x (m-1) (by omega))
    exact sixth_small_margin real_x (full_density_nonneg x) density (by exact_mod_cast bound)
  by_cases middle : B^2 ≤ (2*x)^3
  · have endpoint : x^11 ≤ (2^a)^20 := by
      calc _ ≤ (2*x)^11 := Nat.pow_le_pow_left scale_x 11
           _ ≤ B^10 := le_of_lt (lt_of_not_ge small)
           _ = _ := by rw [end_square,← pow_mul]
    have bound := sixth_middle_modulus x B (D .middle) middle (modulus .middle)
    apply finish .middle (cut_mass.trans (sixth_outer_middle order endpoint))
    exact sixth_middle_margin real_x (full_density_nonneg x) density (by exact_mod_cast bound)
  · have endpoint : x^3 ≤ (2^a)^4 := by
      calc _ ≤ (2*x)^3 := Nat.pow_le_pow_left scale_x 3
           _ ≤ B^2 := le_of_lt (lt_of_not_ge middle)
           _ = _ := by rw [end_square,← pow_mul]
    have bound := sixth_high_modulus x B (D .high) (by simpa only [pow_one] using window.2) (modulus .high)
    apply finish .high (cut_mass.trans (sixth_outer_large order endpoint))
    exact sixth_high_margin real_x (full_density_nonneg x) density (by exact_mod_cast bound)

/-- Uniform sixth-power estimate for the canonical Jacobsthal covering length. -/
theorem Y_polynomial_6 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^65554*x^6 := by
  by_cases large : 2^65536 < x
  · exact (Y_sixth_of_large x large).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by decide : 18 ≤ 65554)))
  by_cases medium : 2^2048 < x
  · have high : x≤2^65536 := by omega
    calc
      _ ≤ 2^18*x^7 := Y_seventh_of_large x medium
      _ = (2^18*x)*x^6 := by ring
      _ ≤ (2^18*2^65536)*x^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ = 2^65554*x^6 := congrArg (fun a : ℕ => a*x^6) (by decide : 2^18*2^65536=2^65554)
  · have high : x≤2^2048 := by omega
    calc
      _ ≤ 2^6158*x^7 := Y_polynomial_7 x hx
      _ = (2^6158*x)*x^6 := by ring
      _ ≤ (2^6158*2^2048)*x^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ ≤ 2^65554*x^6 := Nat.mul_le_mul_right _ (by decide)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_sixth_of_large
#print axioms Fleet687.Bonferroni.Y_polynomial_6

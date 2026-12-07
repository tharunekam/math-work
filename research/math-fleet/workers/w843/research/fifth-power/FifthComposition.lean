import FifthArithmetic
import FifthBudget
import SixthComposition

/-! A uniform polynomial estimate using the actual last prime-block endpoint. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem Y_fifth_of_large (x : ℕ) (large : 2^1048576 < x) : Erdos687.Y x ≤ 2^18*x^5 := by
  have hx : 2 ≤ x := by omega
  let m := (x.log2+1).log2+1
  let Q := reversedScaleBlock x m
  let cap (j : ℕ) := min x (2^(2^(m-j)))
  let base := fun mode => ∏ j ∈ range m, (cap j)^(2*fifthOrder mode j)
  let D := fun mode => 2*x*base mode
  let B := blockScale m
  let a := 2^(m-1)
  have window := canonical_block_window x hx
  have large_m : 21 ≤ m := by
    by_contra! small
    have scale : blockScale m ≤ blockScale 20 := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 20))
    have impossible : x ≤ 2^1048576 := window.1.trans scale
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
  have modulus (mode : FifthMode) : (D mode)^384 ≤ 2^384*x^384*B^(fifthCoefficient mode) :=
    fifth_modulus mode x m (by omega) cap (fun j _ => min_le_right ..)
  have density := full_density_sixteenth x ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by decide : 2048≤1048576)).trans large.le)
  have real_x : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have finish (mode : FifthMode)
      (outside : (∑ p ∈ Q 0, (p:ℝ)⁻¹) ≤ fifthOuter mode)
      (margin : (D mode:ℝ) < (2^18*(x:ℝ)^5)*fullPrimeDensity x/512) :
      Erdos687.Y x ≤ 2^18*x^5 := by
    have setup := scale_setup x m (fifthOrder mode) hx window.1
    have one := accumulated_one_extra 2 x Q (fifthOrder mode) cap m (by decide) caps size setup.1
    have moduli : ∀ T ∈ (accumulated 2 Q (fifthOrder mode) m).core ∪
        (accumulated 2 Q (fifthOrder mode) m).extra, (∏ p ∈ T, p) ≤ D mode := by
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
    have moments := fifth_moments x m large_m mode outside
    have strict : Erdos687.Y x < 2^18*x^5 := by
      apply Y_lt_of_block_density (x := x) (D := D mode) 512 (by decide) 2 m Q (fifthOrder mode)
        setup.1 setup.2 moduli moments.1 _ _
      · convert moments.2 using 1 <;> norm_num
      · push_cast
        exact margin
    exact strict.le
  have order : 1048576 ≤ a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 20 ≤ m-1 by omega)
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
  by_cases first : B^4 ≤ (2*x)^5
  · have bound := fifth_first_modulus x B (D .first) first (modulus .first)
    apply finish .first (fifth_scale_mass x (m-1) (by omega))
    exact fifth_margin real_x (full_density_nonneg x) density 96 7331 (by decide)
      (by exact_mod_cast bound) (by decide)
  by_cases second : B^2 ≤ (2*x)^3
  · have endpoint : x^5 ≤ (2^a)^8 := by
      calc _ ≤ (2*x)^5 := Nat.pow_le_pow_left scale_x 5
           _ ≤ B^4 := le_of_lt (lt_of_not_ge first)
           _ = _ := by rw [end_square,←pow_mul]
    have bound := fifth_second_modulus x B (D .second) second (modulus .second)
    apply finish .second (cut_mass.trans (fifth_outer_second order endpoint))
    exact fifth_margin real_x (full_density_nonneg x) density 48 3669 (by decide)
      (by exact_mod_cast bound) (by decide)
  by_cases third : B^25 ≤ (2*x)^43
  · have endpoint : x^3 ≤ (2^a)^4 := by
      calc _ ≤ (2*x)^3 := Nat.pow_le_pow_left scale_x 3
           _ ≤ B^2 := le_of_lt (lt_of_not_ge second)
           _ = _ := by rw [end_square,←pow_mul]
    have bound := fifth_third_modulus x B (D .third) third (modulus .third)
    apply finish .third (cut_mass.trans (fifth_outer_third order endpoint))
    exact fifth_margin real_x (full_density_nonneg x) density 600 47053 (by decide)
      (by exact_mod_cast bound) (by decide)
  by_cases fourth : B^100 ≤ (2*x)^183
  · have endpoint : x^43 ≤ (2^a)^50 := by
      calc _ ≤ (2*x)^43 := Nat.pow_le_pow_left scale_x 43
           _ ≤ B^25 := le_of_lt (lt_of_not_ge third)
           _ = _ := by rw [end_square,←pow_mul]
    have bound := fifth_fourth_modulus x B (D .fourth) fourth (modulus .fourth)
    apply finish .fourth (cut_mass.trans (fifth_outer_fourth order endpoint))
    exact fifth_margin real_x (full_density_nonneg x) density 2400 189009 (by decide)
      (by exact_mod_cast bound) (by decide)
  by_cases fifth : B^20 ≤ (2*x)^39
  · have endpoint : x^183 ≤ (2^a)^200 := by
      calc _ ≤ (2*x)^183 := Nat.pow_le_pow_left scale_x 183
           _ ≤ B^100 := le_of_lt (lt_of_not_ge fourth)
           _ = _ := by rw [end_square,←pow_mul]
    have bound := fifth_fifth_modulus x B (D .fifth) fifth (modulus .fifth)
    apply finish .fifth (cut_mass.trans (fifth_outer_fifth order endpoint))
    exact fifth_margin real_x (full_density_nonneg x) density 480 37905 (by decide)
      (by exact_mod_cast bound) (by decide)
  have endpoint : x^39 ≤ (2^a)^40 := by
    calc _ ≤ (2*x)^39 := Nat.pow_le_pow_left scale_x 39
         _ ≤ B^20 := le_of_lt (lt_of_not_ge fifth)
         _ = _ := by rw [end_square,←pow_mul]
  have bound := fifth_last_modulus x B (D .last) (by simpa only [pow_one] using window.2) (modulus .last)
  apply finish .last (cut_mass.trans (fifth_outer_last order endpoint))
  exact fifth_margin real_x (full_density_nonneg x) density 24 1550 (by decide)
    (by exact_mod_cast bound) (by decide)

/-- A uniform fifth-power estimate including the initial integer cutoffs. -/
theorem Y_polynomial_5 (x : ℕ) (hx : 2≤x) : Erdos687.Y x ≤ 2^1048594*x^5 := by
  by_cases large : 2^1048576 < x
  · exact (Y_fifth_of_large x large).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by decide : 18≤1048594)))
  by_cases medium : 2^65536 < x
  · have high : x≤2^1048576 := by omega
    calc
      _ ≤ 2^18*x^6 := Y_sixth_of_large x medium
      _ = (2^18*x)*x^5 := by ring
      _ ≤ (2^18*2^1048576)*x^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ = 2^1048594*x^5 := congrArg (fun a:ℕ => a*x^5) (by decide : 2^18*2^1048576=2^1048594)
  · have high : x≤2^65536 := by omega
    calc
      _ ≤ 2^65554*x^6 := Y_polynomial_6 x hx
      _ = (2^65554*x)*x^5 := by ring
      _ ≤ (2^65554*2^65536)*x^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ ≤ 2^1048594*x^5 := Nat.mul_le_mul_right _ (by decide)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_fifth_of_large
#print axioms Fleet687.Bonferroni.Y_polynomial_5

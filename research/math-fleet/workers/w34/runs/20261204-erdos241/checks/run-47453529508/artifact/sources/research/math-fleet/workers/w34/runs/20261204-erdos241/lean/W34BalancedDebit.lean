import W34ProperResidual
import W34PairAverages

/-! # Averaged debit from the complete proper-block kernel bound -/

open scoped BigOperators
open W34Signed W34PackingFamily W34DenseEnergy W34ResidualInterval W34ProperResidual
open W34PairAverages

namespace W34BalancedDebit

theorem kernel_debit (m H T : ℝ) (d : ℤ) (hm : 0≤ m) (hH : 0<H)
    (hd : |(d:ℝ)| ≤ H+T) :
    2*m*|(d:ℝ)| + (3*H+T)*kernel m H d ≤ 2*m*(3*H+T) := by
  let y := |(d:ℝ)|
  have hy : 0≤y := abs_nonneg _
  have hden : 0 < 2*H+y := by linarith
  have hq : kernel m H d * (2*H+y) = 4*m*H := by
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have he := congrArg (fun w : ℝ => (3*H+T)*w) hq
  dsimp only at he
  have hp := mul_nonneg (mul_nonneg hm hy) (sub_nonneg.mpr hd)
  change 2*m*y + (3*H+T)*kernel m H d ≤ 2*m*(3*H+T)
  apply (mul_le_mul_iff_of_pos_right hden).mp
  change 0 ≤ m*y*(H+T-y) at hp
  nlinarith only [he,hp]

theorem full_debit {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (L U : ℝ) (hLU : L<U) (hpos : ∀ x ∈ A, L ≤ (x:ℝ) ∧ (x:ℝ) ≤ U) :
    2*(A.card:ℝ)*total A t +
      (3*(U-L)+|(t:ℝ)|)*(36*((properBlocks A t).card:ℝ)) ≤
      2*(A.card:ℝ)^3*(3*(U-L)+|(t:ℝ)|) := by
  let m : ℝ := (A.card:ℝ)
  let H := U-L
  let T := |(t:ℝ)|
  let P := A ×ˢ A
  have hH : 0<H := sub_pos.mpr hLU
  have hT : 0≤T := abs_nonneg _
  have hm : 0≤ m := Nat.cast_nonneg _
  have hpoint (p : ℕ × ℕ) (hp : p ∈ P) : |(residual t p:ℝ)| ≤ H+T := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hiL,hiU⟩ := hpos _ hi
    obtain ⟨hjL,hjU⟩ := hpos _ hj
    have hbase : |(p.2:ℝ)-(p.1:ℝ)| ≤ H := abs_le.mpr ⟨by dsimp [H]; linarith,by dsimp [H]; linarith⟩
    obtain ⟨htl,htu⟩ : -T ≤ (t:ℝ) ∧ (t:ℝ) ≤ T := abs_le.mp (le_refl T)
    simp only [W34DenseEnergy.residual,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    apply abs_le.mpr
    obtain ⟨ha,hb⟩ := abs_le.mp hbase
    constructor <;> linarith
  have hsum := Finset.sum_le_sum (s:=P) (fun p hp =>
    kernel_debit m H T (residual t p) hm hH (hpoint p hp))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard : (P.card:ℝ)=m^2 := by simp [P,m,pow_two]
  simp only [hcard] at hsum
  have hp := proper_interval_no_error hB3 t L U hLU hpos
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 3*H+T by linarith)
  change 2*m*(∑ p ∈ P, |(residual t p:ℝ)|) +
    (3*H+T)*(36*((properBlocks A t).card:ℝ)) ≤ 2*m^3*(3*H+T)
  change (3*H+T)*(36*((properBlocks A t).card:ℝ)) ≤
    (3*H+T)*(∑ p ∈ P, kernel m H (residual t p)) at hmul
  nlinarith only [hsum,hmul]

theorem combine_slacks {theta u D : ℝ} (hθ : 0≤theta) (hD : 0≤D) (hD1 : D≤1)
    (ht : u ≤ D*(3+u)) (hm : 3*theta*(1/2-u) ≤ D*(3+u)) :
    theta ≤ (2+7*theta)*D := by
  have h1 := mul_le_mul_of_nonneg_left ht (show 0≤D+3*theta by linarith)
  have h2 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hD1)
  nlinarith only [h1,h2]

theorem cubic_coefficient {theta D : ℝ} (hθ : 0≤theta) (hD : D≤1-18*theta)
    (h : theta ≤ (2+7*theta)*D) :
    36*theta ≤ (6/7)*(Real.sqrt 53-5) := by
  have hp := mul_le_mul_of_nonneg_left hD (show 0≤2+7*theta by linarith)
  have hpoly : 126*theta^2+30*theta ≤ 2 := by nlinarith only [hp,h]
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 53 by norm_num)
  have hr0 := Real.sqrt_nonneg (53:ℝ)
  by_contra! hbad
  have hx : Real.sqrt 53 < 42*theta+5 := by linarith
  have hpos := mul_pos (sub_pos.mpr hx) (show 0 < 42*theta+5+Real.sqrt 53 by linarith)
  nlinarith only [hr,hpos,hpoly]

end W34BalancedDebit

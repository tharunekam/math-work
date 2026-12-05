import W34BalancedSelection
import W34BalancedDebit
import W34SixFiberCover

/-! # A density-independent improvement of the finite nonzero sixth-energy bound -/

open scoped BigOperators
open W34Signed W34PackingFamily W34PackingVectors W34EndpointRow W34DensestSubset
open W34BalancedSelection W34BalancedDebit W34PairAverages W34Energy W34SixFiberCover

namespace W34BalancedGap

theorem scalar_assembly {k theta F R T d X S : ℝ}
    (hk : 2<k) (hθ : 0≤theta) (hR : 0<R) (hT : 0≤T)
    (hf : F=theta*k^3) (hcap : 18*F≤k^3)
    (hdeg : theta*(k^3-(k-1)^3)≤d)
    (hrow : d*R ≤ d*T+(k-2)*X)
    (htotal : k^2*T≤S) (hspread : k*X≤S)
    (hker : 2*k*S+(6*R+T)*(36*F) ≤ 2*k^3*(6*R+T)) :
    36*theta ≤ (6/7)*(Real.sqrt 53-5) := by
  let D := 1-18*theta
  let W := D*(6*R+T)
  have hk0 : 0<k := by linarith
  have hbase : (18*theta)*k^3 ≤ 1*k^3 := by rw [hf] at hcap; nlinarith only [hcap]
  have hcap' := (mul_le_mul_iff_of_pos_right (pow_pos hk0 3)).mp hbase
  have hD : 0≤D := sub_nonneg.mpr hcap'
  have hD1 : D≤1 := by dsimp [D]; linarith
  have hW : 0≤W := mul_nonneg hD (by linarith)
  have hS : S ≤ k^2*W := by
    apply (mul_le_mul_iff_of_pos_left (show 0<2*k by linarith)).mp
    dsimp only [W,D]
    rw [hf] at hker
    nlinarith only [hker]
  have hT' : T≤W :=
    (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hk0)).mp (htotal.trans hS)
  have hX : X ≤ k*W := by
    apply (mul_le_mul_iff_of_pos_left hk0).mp
    nlinarith only [hspread,hS]
  have hdmin : 3*theta*k*(k-2) ≤ d := by
    nlinarith only [hdeg,mul_nonneg hθ (show 0≤3*k+1 by linarith)]
  have hM : 3*theta*(R-T) ≤ W := by
    by_cases hr : 0≤R-T
    · have hq := mul_le_mul_of_nonneg_right hdmin hr
      have hx := mul_le_mul_of_nonneg_left hX (show 0≤k-2 by linarith)
      apply (mul_le_mul_iff_of_pos_left (mul_pos hk0 (sub_pos.mpr hk))).mp
      nlinarith only [hq,hx,hrow]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge hr)).trans hW
  have hfirst := mul_le_mul_of_nonneg_left hT' (show 0≤D+3*theta by linarith)
  have hsecond := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hD1)
  dsimp only [W] at hfirst hsecond
  have helim : theta*R ≤ ((2+7*theta)*D)*R := by nlinarith only [hfirst,hsecond]
  exact cubic_coefficient hθ (le_refl D) ((mul_le_mul_iff_of_pos_right hR).mp helim)

theorem maximizing_subset_bound {A B : Finset ℕ} {t : ℤ}
    (hB3 : IsB3 B) (hBA : B ⊆ A)
    (hmax : ∀ C ⊆ A, C.Nonempty → density (weight t) C ≤ density (weight t) B)
    (hF : 0 < weight t B) :
    36*density (weight t) B ≤ (6/7)*(Real.sqrt 53-5) := by
  have hk6 := card_ge_six_of_block hF
  have hk : 2 ≤ B.card := by omega
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,hv,hR,hpos⟩ := far_endpoint hk
  let R := |centeredLabel B v|
  let k : ℝ := (B.card:ℝ)
  let θ := density (weight t) B
  let F : ℝ := ((properBlocks B t).card:ℝ)
  have hθ : 0≤θ := by dsimp [θ,density]; positivity
  have hf : F=θ*k^3 := (density_mul_card_cube (w:=weight t) hB).symm
  have hcn := block_count_bound hB3 (show properBlocks B t ⊆ properBlocks B t from fun _ h => h)
  have hnat : 18*(properBlocks B t).card ≤ B.card^3 :=
    hcn.trans (by
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _))
  have hcap : 18*F≤k^3 := by
    dsimp only [F,k]
    exact_mod_cast hnat
  have hR' : 0<R := hR
  have hrange : meanLabel B-R < meanLabel B+R := by linarith
  have hker := full_debit hB3 t (meanLabel B-R) (meanLabel B+R) hrange hpos
  have he : 3*(meanLabel B+R-(meanLabel B-R))=6*R := by ring
  rw [he] at hker
  have hk' : (2:ℝ)<k := by
    dsimp only [k]
    exact_mod_cast (show 2<B.card by omega)
  exact scalar_assembly hk' hθ hR' (abs_nonneg (t:ℝ)) hf hcap
    (densest_degree t hBA hmax hv hk)
    (endpoint_degree_bound hB3 (fun _ h => h) hk hv)
    (card_sq_mul_abs_shift_le B t)
    (card_mul_sum_abs_centered_le (by omega : 0<B.card) t) hker

theorem proper_balanced_gap {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    36*((properBlocks A t).card:ℝ) ≤ (6/7)*(Real.sqrt 53-5)*(A.card:ℝ)^3 := by
  have hroot : (5:ℝ) ≤ Real.sqrt 53 :=
    (show (5:ℝ)=Real.sqrt 25 by norm_num).trans_le (Real.sqrt_le_sqrt (by norm_num))
  have hC : 0≤(6/7:ℝ)*(Real.sqrt 53-5) := mul_nonneg (by norm_num) (sub_nonneg.mpr hroot)
  by_cases hzero : weight t A=0
  · have h0 : ((properBlocks A t).card:ℝ)=0 := by exact_mod_cast hzero
    rw [h0,mul_zero]
    exact mul_nonneg hC (by positivity)
  · have hk := card_ge_six_of_block (Nat.pos_of_ne_zero hzero)
    have ha : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B,hBA,hB,hmax⟩ := exists_densest A (weight t) ha
    have hle := hmax A (fun _ h => h) ha
    have hpos : 0<density (weight t) A := by
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hzero)
        (pow_pos (by exact_mod_cast Finset.card_pos.mpr ha) 3)
    have hθ := hpos.trans_le hle
    have hF : 0 < weight t B := by
      by_contra! hn
      have hz : weight t B=0 := by omega
      simp [density,hz] at hθ
    have hsub : IsB3 B := by
      intro m n hm hn hms hns hs
      exact hB3 m n hm hn (fun x hx => hBA (hms x hx)) (fun x hx => hBA (hns x hx)) hs
    have hlim := maximizing_subset_bound hsub hBA hmax hF
    have hcoef := (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ)≤36)).trans hlim
    have hmul := mul_le_mul_of_nonneg_right hcoef (show (0:ℝ) ≤ (A.card:ℝ)^3 by positivity)
    rw [mul_assoc,density_mul_card_cube ha] at hmul
    exact hmul

theorem ordered_balanced_gap {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ} (ht : t≠0) :
    (energy6 A t:ℝ) ≤ (6/7)*(Real.sqrt 53-5)*(A.card:ℝ)^3 + 72*(A.card:ℝ)^2 := by
  have h : (energy6 A t:ℝ) ≤
      36*((properBlocks A t).card:ℝ)+72*(A.card:ℝ)^2 := by
    exact_mod_cast energy6_le_proper_plus_exceptions hB3 ht
  linarith only [h,proper_balanced_gap hB3 t]

end W34BalancedGap

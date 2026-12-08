import QuadraticWeylOriginalHits
import LocalizeActualWeylHits

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Log-free sharp rational inverse for an incomplete quadratic Weyl
sum. Localizing the true derivative hits before amplifying removes the
linear derivative's wrap obstruction. All constants are uniform in the
two lower coefficients. -/
theorem sharp_quadratic_weyl_via_original_hits (a b c δ : ℝ) (N : ℕ)
    (dp : 0<δ) (du : δ≤1) (size : (2:ℝ)^19≤δ^6*(N:ℝ))
    (signal : δ*(N:ℝ)≤‖∑ j ∈ range N, originalQuadraticWeyl a b c j‖) :
    ∃ q : ℕ, ∃ z : ℤ, 0<q ∧ (q:ℝ)*δ^2≤80 ∧
      δ^8*(N:ℝ)^2*|(q:ℝ)*a-(z:ℝ)|≤(2:ℝ)^23 := by
  classical
  let D := δ^2*(N:ℝ)
  have d₄ : δ^4≤1 := by simpa only [one_pow] using pow_le_pow_left₀ dp.le du 4
  have d₂ : δ^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ dp.le du 2
  have dn : 0≤D := by dsimp only [D]; positivity
  have big : 524288≤D := by
    have h := mul_le_mul_of_nonneg_right d₄ dn
    dsimp only [D] at h ⊢
    nlinarith only [size,h]
  have pos : 0<D := by linarith only [big]
  let L := ⌊D/128⌋₊
  have lo : D/256≤(L:ℝ) := by
    have near := Nat.lt_floor_add_one (D/128)
    dsimp only [L]
    linarith only [near,big]
  have hi : (L:ℝ)≤D/128 := Nat.floor_le (by positivity)
  have lp : 0<L := Nat.floor_pos.mpr (by linarith only [big])
  have leN : L≤N := by
    have h := mul_le_mul_of_nonneg_right d₂ (Nat.cast_nonneg N)
    have dN : D≤N := by simpa only [one_mul,D] using h
    exact_mod_cast (by linarith only [hi,dN,dn] : (L:ℝ)≤N)
  obtain ⟨S,mass,trueHits⟩ := quadratic_weyl_original_hits a b c δ N dp
    (by change 8≤D; linarith only [big]) signal
  have density : (δ^2/4)*(N:ℝ)≤S.card := by linarith only [mass]
  obtain ⟨_,_,R,localMass,localHits⟩ := localize_actual_weyl_hits S N L (2*a) (4/D) (δ^2/4)
    lp leN (by positivity) (fun h hh => (trueHits h hh).1) density (fun h hh => (trueHits h hh).2)
  let σ := δ^2/8
  let ε := 8/D
  have sp : 0<σ := by dsimp only [σ]; positivity
  have su : σ≤1 := by dsimp only [σ]; linarith only [d₂]
  have smass : σ*(L:ℝ)≤R.card := by dsimp only [σ]; linarith only [localMass]
  have gain : δ^6*(N:ℝ)/16384≤σ^2*(L:ℝ) := calc
    _ = σ^2*(D/256) := by dsimp only [σ,D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (sq_nonneg _)
  have sroom : 20≤σ^2*(L:ℝ) := by nlinarith only [gain,size]
  have nowrap : (L:ℝ)*(2*ε)<1/2 := by
    have h := mul_le_mul_of_nonneg_right hi (show 0≤2*ε by dsimp only [ε]; positivity)
    have eq : D/128*(2*ε)=1/8 := by dsimp only [ε]; field_simp [pos.ne']; ring
    linarith only [h,eq]
  have smallHit (j) (hj : j ∈ R) : ∃ z : ℤ, |(j:ℝ)*(2*a)-(z:ℝ)|≤ε := by
    obtain ⟨_,_,z,ok⟩ := localHits j hj
    exact ⟨z,ok.trans_eq (by dsimp only [ε]; ring)⟩
  obtain ⟨t,z,tp,small,error⟩ := dense_original_weyl_amplification R L (2*a) ε σ
    (fun j hj => (localHits j hj).1) sp su (by dsimp only [ε]; positivity) smass sroom nowrap smallHit
  let e := |(t:ℝ)*(2*a)-(z:ℝ)|
  have res : (δ^6*(N:ℝ)/16384)*e≤320/D := by
    have h := (mul_le_mul_of_nonneg_right gain (show 0≤e from abs_nonneg _)).trans error
    exact h.trans_eq (by dsimp only [ε]; ring)
  have scaled := (le_div_iff₀ pos).mp res
  refine ⟨2*t,z,Nat.mul_pos (by decide) tp,?_,?_⟩
  · dsimp only [σ] at small
    push_cast
    nlinarith only [small]
  · have rel : ((2*t:ℕ):ℝ)*a=(t:ℝ)*(2*a) := by push_cast; ring
    rw [rel]
    change δ^8*(N:ℝ)^2*e≤_
    dsimp only [D] at scaled
    nlinarith only [scaled]

end E138Regularity.Higher

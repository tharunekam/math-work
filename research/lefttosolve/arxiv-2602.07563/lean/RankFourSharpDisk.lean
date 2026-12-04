import RankFourSharpEndpoint
import RankFourSquareRoot
import RankFourMobius

noncomputable section

open Set

namespace WastlundRankFourSharpDisk

open WastlundRankFourSharpBase WastlundRankFourSharpData WastlundRankFourSharpEndpoint
open WastlundRankFourFormula WastlundRankFourTableIdentity WastlundRankFourExtremum
open WastlundRankFourSquareRoot WastlundRankFourMobius

private theorem transfer {m n t : ℝ} (hm : 0 < m) (hn : 0 < n) (ht : 0 ≤ t)
    (z w : ℂ) (hd : 2+w ≠ 0)
    (hc : z*(1600*(1+(t:ℂ))*(2+w)) =
      ((m:ℂ)*(n:ℂ))*((430+431*(t:ℂ))*(1+2*w))) :
    rawNumerator (m:ℂ) (n:ℂ) z = 0 ↔ family (m-4) (n-4) t w = 0 := by
  have mx : ((m-4 : ℝ) : ℂ)+4=(m:ℂ) := by push_cast; ring
  have ny : ((n-4 : ℝ) : ℂ)+4=(n:ℂ) := by push_cast; ring
  have he := base_identity ((m-4 : ℝ) : ℂ) ((n-4 : ℝ) : ℂ)
    ((430+431*(t:ℂ))*(1+2*w)) (1600*(1+(t:ℂ))*(2+w))
  rw [mx,ny,family_eq] at he
  rw [homogenize _ _ _ _ _ hc] at he
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht' : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (show 1+t ≠ 0 by linarith)
  have hleft : (1600*(1+(t:ℂ))*(2+w))^6 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) ht') hd)
  have hright : ((m:ℂ)*(n:ℂ))^4 ≠ 0 := pow_ne_zero _ (mul_ne_zero hm' hn')
  constructor
  · intro h
    rw [h,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hright
  · intro h
    rw [h,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hleft

/-- At an isolating square sextic root the unique zero in the common closed
disk of the real-parameter rank-four family is the positive square endpoint.
The variable u here is normalized: the physical variable is mn*u/4. -/
theorem boundary {r : ℝ} (hr : r ∈ Ioo (43/40 : ℝ) (431/400))
    (hp : squareSextic r = 0) {m n : ℝ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    rawNumerator (m:ℂ) (n:ℂ) (((m:ℂ)*(n:ℂ))*u/4) = 0 ↔
      m=4 ∧ n=4 ∧ u=(r:ℂ) := by
  have hrp : 0 < r := by linarith [hr.1]
  have hrnz : (r:ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  let t := (400*r-430)/(431-400*r)
  have hd : 0 < 431-400*r := by linarith [hr.2]
  have ht : 0 ≤ t := div_nonneg (by linarith [hr.1]) hd.le
  have hrel : 400*r*(1+t)=430+431*t := by
    unfold t; field_simp [hd.ne'] <;> ring
  have hrel' : (400:ℂ)*(r:ℂ)*(1+(t:ℂ))=430+431*(t:ℂ) := by exact_mod_cast hrel
  have zer : family 0 0 t 1 = 0 := by
    have hz4 : rawNumerator 4 4 (4*(r:ℂ)) = 0 := by rw [square_eval,hp]; simp
    have hfour : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
    have hs := (transfer (m:=4) (n:=4) (by norm_num) (by norm_num) ht
      (4*(r:ℂ)) 1 (by norm_num) (by rw [hfour]; linear_combination 48*hrel')).mp hz4
    simpa using hs
  have h0 : endpoint 0 0 t = 0 := by
    rw [family_one] at zer
    exact_mod_cast zer
  let v : ℂ := u/(r:ℂ)
  let w := diskMap v
  have hv : ‖v‖ ≤ 1 := by
    change ‖u/(r:ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp, div_le_one hrp]
    exact hu
  have hw : ‖w‖ ≤ 1 := diskMap_norm_le hv
  have hdw : 2+w ≠ 0 := inverse_denominator_ne_zero hv
  have hscale : u*(2+w) = (r:ℂ)*(1+2*w) := by
    have hv' : v*(2+w) = 1+2*w := diskMap_identity hv
    have hrv : (r:ℂ)*v=u := by unfold v; field_simp
    rw [← hv', ← mul_assoc, hrv]
  have hc : (((m:ℂ)*(n:ℂ))*u/4)*(1600*(1+(t:ℂ))*(2+w)) =
      ((m:ℂ)*(n:ℂ))*((430+431*(t:ℂ))*(1+2*w)) := by
    rw [← hrel']
    linear_combination 400*(m:ℂ)*(n:ℂ)*(1+(t:ℂ))*hscale
  have he := transfer (by linarith : 0 < m) (by linarith : 0 < n) ht _ _ hdw hc
  rw [he, family_zero_iff (sub_nonneg.mpr hm) (sub_nonneg.mpr hn) ht h0 w hw]
  constructor
  · rintro ⟨hw1,hx,hy⟩
    rw [hw1] at hscale
    refine ⟨by linarith,by linarith,?_⟩
    linear_combination (1/3:ℂ)*hscale
  · rintro ⟨rfl,rfl,h⟩
    have hv1 : v=1 := by change u/(r:ℂ)=1; rw [h, div_self hrnz]
    refine ⟨?_,by ring,by ring⟩
    change diskMap v = 1
    rw [hv1]
    norm_num [diskMap]

theorem sharp :
    ∃ r : ℝ, r ∈ Ioo (43/40 : ℝ) (431/400) ∧ deriv squareSextic r < 0 ∧
      ∀ m n : ℝ, 4 ≤ m → 4 ≤ n → ∀ u : ℂ, ‖u‖ ≤ r →
        (rawNumerator (m:ℂ) (n:ℂ) (((m:ℂ)*(n:ℂ))*u/4)=0 ↔
          m=4 ∧ n=4 ∧ u=(r:ℂ)) := by
  obtain ⟨r,⟨hr,hz,hder⟩,_⟩ := existsUnique_simple_zero
  exact ⟨r,hr,hder,fun _ _ hm hn _ hu => boundary hr hz hm hn hu⟩

end WastlundRankFourSharpDisk

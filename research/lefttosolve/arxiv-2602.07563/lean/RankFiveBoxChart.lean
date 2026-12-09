import RankFiveBoxTransfer

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBoxChart

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer

def bounded (lo hi x : ℝ) (p : Dim) : ℝ := (x-lo)^p.val * (hi-x)^(10-p.val)
def unbounded (lo x : ℝ) (p : Dim) : ℝ := (x-lo)^p.val

theorem bounded_ok {lo hi x : ℝ} (hlt : lo < hi) (hx : lo ≤ x) (hy : x ≤ hi) :
    (∀ p, 0 ≤ bounded lo hi x p) ∧ ∃ p, 0 < bounded lo hi x p := by
  constructor
  · intro p
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx) _) (pow_nonneg (sub_nonneg.mpr hy) _)
  · by_cases h : x = hi
    · subst x
      refine ⟨(10 : Dim), ?_⟩
      simpa [bounded] using (pow_pos (sub_pos.mpr hlt) 10)
    · refine ⟨(0 : Dim), ?_⟩
      simpa [bounded] using (pow_pos (sub_pos.mpr (lt_of_le_of_ne hy h)) 10)

theorem unbounded_ok {lo x : ℝ} (h : lo ≤ x) :
    (∀ p, 0 ≤ unbounded lo x p) ∧ ∃ p, 0 < unbounded lo x p :=
  ⟨fun p => pow_nonneg (sub_nonneg.mpr h) _, ⟨0, by simp [unbounded]⟩⟩

theorem chart {u : ℂ} (hu : ‖u‖ ≤ (26/25 : ℝ)) (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ u * (25*((b : ℂ)+a*w)) = 26*((a : ℂ)+b*w) := by
  let v : ℂ := 25*u/26
  have hv : ‖v‖ ≤ 1 := by
    have he : ‖v‖ = 25*‖u‖/26 := by norm_num [v, norm_div, norm_mul]
    rw [he]
    linarith
  have hd : (b : ℂ) - a*v ≠ 0 := by
    intro hz
    have he := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos (ha.trans hb)] at he
    nlinarith [mul_le_of_le_one_right ha.le hv]
  let w : ℂ := ((b : ℂ)*v-a)/(b-a*v)
  have hiv : ‖(b : ℂ)-a*v‖^2 - ‖(b : ℂ)*v-a‖^2 = (b^2-a^2)*(1-‖v‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hb2 : 0 ≤ b^2-a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (add_nonneg (ha.trans hb).le ha.le)]
  have hv2 : 0 ≤ 1-‖v‖^2 := by
    have hs : ‖v‖^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = ((b : ℂ)*v-a)/(b-a*v) from rfl, norm_div, div_le_one (norm_pos_iff.mpr hd)]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [mul_nonneg hb2 hv2]
  refine ⟨w,hw,?_⟩
  have huv : 25*u = 26*v := by dsimp [v]; ring
  have hwd : w*((b:ℂ)-a*v) = (b:ℂ)*v-a := (eq_div_iff hd).mp rfl
  have hinv : v*((b:ℂ)+a*w) = a+b*w := by
    linear_combination -hwd
  calc
    _ = 25*u*((b:ℂ)+a*w) := by ring
    _ = 26*(v*((b:ℂ)+a*w)) := by rw [huv]; ring
    _ = _ := by rw [hinv]

theorem homogenized (e d u : ℂ) (h : u*d = e) (k : Dim) :
    e^k.val * d^(10-k.val) = d^10 * u^k.val := by
  rw [← h, mul_pow, mul_assoc, ← pow_add]
  have hk : k.val + (10-k.val) = 10 := by omega
  rw [hk, mul_comm]

def numerator (m n : ℝ) (u : ℂ) : ℂ :=
  pair (lookup raw : Source) (fun i => ((m-5 : ℝ) : ℂ)^i.val)
    (fun j => ((n-5 : ℝ) : ℂ)^j.val) (fun t => u^t.val)

/-- Chart weights give scales in the three coordinates independently. -/
theorem scaled_pair (c : Source) (A B D : ℂ) (x y z : Dim → ℂ) :
    pair c (fun i => A*x i) (fun j => B*y j) (fun k => D*z k) =
      (A*B*D)*pair c x y z := by
  simp only [pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end WastlundRankFiveBoxChart

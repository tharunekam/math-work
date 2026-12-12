import FormalConjectures.ErdosProblems.«661»
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

namespace Fleet661RotationPlotkin

theorem cancel_coprime (a b z : GaussianInt) (hc : IsCoprime a b)
    (hd : b ∣ a * z) : b ∣ z := by
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨k, hk⟩ := hd
  refine ⟨u * k + v * z, ?_⟩
  calc
    z = (u * a + v * b) * z := by rw [huv, one_mul]
    _ = u * (a * z) + v * (b * z) := by ring
    _ = b * (u * k + v * z) := by rw [hk]; ring

theorem conjugate_dvd_of_trace (g w : GaussianInt) (hgw : g ∣ w)
    (ht : star g ∣ w + star w) : star g ∣ w := by
  obtain ⟨k, hk⟩ := hgw
  have hs : star g ∣ star w := ⟨star k, by rw [hk, star_mul] <;> ring⟩
  simpa using dvd_sub ht hs

theorem combined_norm_budget (ga gs a z : GaussianInt)
    (ha : ga ∣ a) (hz : gs ^ 2 ∣ z)
    (hca : IsCoprime a (star (ga * gs)))
    (hcs : IsCoprime (gs ^ 2) (star (ga * gs)))
    (htrace : star (ga * gs) ∣ a * z + star (a * z)) :
    ga.norm * gs.norm ^ 3 ∣ z.norm := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨Z, hZ⟩ := hz
  have hp : ga * gs ∣ a * z := ⟨A * gs * Z, by rw [hA, hZ]; ring⟩
  have h1 := cancel_coprime a (star (ga * gs)) z hca
    (conjugate_dvd_of_trace (ga * gs) (a * z) hp htrace)
  have h2 : star (ga * gs) ∣ gs ^ 2 * Z := by rw [← hZ]; exact h1
  obtain ⟨k, hk⟩ := cancel_coprime (gs ^ 2) (star (ga * gs)) Z hcs h2
  refine ⟨k.norm, ?_⟩
  rw [hZ, hk]
  simp only [pow_two, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  ring

theorem pair_budget (P S D C L : ℝ) (hs : 0 < S) (hd : 0 ≤ D)
    (hlo : P * S ^ 3 ≤ L) (hhi : L ≤ C * (S * D) ^ 2) :
    P * (S * D) ≤ C * D ^ 3 := by
  have hmul : S ^ 2 * (P * (S * D)) ≤ S ^ 2 * (C * D ^ 3) := calc
    _ = (P * S ^ 3) * D := by ring
    _ ≤ L * D := mul_le_mul_of_nonneg_right hlo hd
    _ ≤ (C * (S * D) ^ 2) * D := mul_le_mul_of_nonneg_right hhi hd
    _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left h (pow_pos hs 2))

theorem five_excluded (P T C : ℝ) (hT : 0 < T) (hC : 0 ≤ C)
    (h : (P * T) ^ 10 ≤ C ^ 10 * T ^ 18) (hsep : C ^ 5 * T ^ 4 < P ^ 5) : False := by
  have hn : 0 ≤ C ^ 5 * T ^ 4 := by positivity
  have hp : 0 < P ^ 5 + C ^ 5 * T ^ 4 := by linarith
  have hsq : (C ^ 5 * T ^ 4) ^ 2 < (P ^ 5) ^ 2 := by
    have hh := mul_pos (sub_pos.mpr hsep) hp
    nlinarith
  have hm := mul_lt_mul_of_pos_right hsq (pow_pos hT 10)
  have hl : C ^ 10 * T ^ 18 < (P * T) ^ 10 := calc
    _ = (C ^ 5 * T ^ 4) ^ 2 * T ^ 10 := by ring
    _ < (P ^ 5) ^ 2 * T ^ 10 := hm
    _ = _ := by ring
  exact (not_lt_of_ge h) hl

theorem binary_cut_bound (m k : ℝ) : 4 * k * (m - k) ≤ m ^ 2 := by
  nlinarith [sq_nonneg (m - 2 * k)]

theorem factor_flip_norm (u a b : GaussianInt) :
    (u * a * star b).norm = (u * star a * b).norm := by
  simp only [Zsqrtd.norm_mul, Zsqrtd.norm_conj]

theorem common_fiber_factor (P T : ℤ) (alpha beta g h s v y : GaussianInt)
    (hh : (P : GaussianInt) * beta = g * h)
    (hs : (T : GaussianInt) * alpha = g * s)
    (hy : s - v = h * y) :
    (T : GaussianInt) * alpha - (P : GaussianInt) * beta * y = g * v := by
  have hy' : s - h * y = v := by rw [← hy]; ring
  calc
    _ = g * (s - h * y) := by rw [hs, hh]; ring
    _ = _ := by rw [hy']

theorem common_fiber_norm (g v w : GaussianInt) (Q L : ℤ)
    (hg : g.norm = Q) (hv : v.norm = L) (hw : w = g * v) : w.norm = Q * L := by
  rw [hw, Zsqrtd.norm_mul, hg, hv]

end Fleet661RotationPlotkin

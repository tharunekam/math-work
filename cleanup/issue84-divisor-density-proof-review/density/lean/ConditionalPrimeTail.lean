import PrimeTail
import CRTDensity

/-! Reciprocals of large prime divisors on a periodic arithmetic condition. -/

namespace A382837Density

open Finset Filter A071324.Density A071324.PrimeShell
open scoped Topology

theorem dvd_periodic (p : ℕ) : Function.Periodic (fun n : ℕ => p ∣ n) p := by
  intro n
  exact propext (Nat.dvd_add_iff_left (dvd_refl p)).symm

theorem periodMean_dvd (p : ℕ) (hp : 0 < p) :
    periodMean (fun n : ℕ => p ∣ n) p = 1/(p : ℝ) := by
  classical
  have he : (range p).filter (fun n => p ∣ n) = {0} := by
    ext n
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hn, hdiv⟩
      by_contra h
      exact (not_le_of_gt hn) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdiv)
    · rintro rfl
      exact ⟨hp, dvd_zero _⟩
  have hc : periodCount (fun n : ℕ => p ∣ n) p = 1 := by
    calc
      _ = ((range p).filter (fun n => p ∣ n)).card := by
        unfold periodCount
        apply congrArg Finset.card
        ext n
        simp only [mem_filter]
      _ = 1 := by rw [he, card_singleton]
  simp only [periodMean, hc, Nat.cast_one]

theorem tendsto_weightedMean_window {F : ℕ → Prop} {m Z T : ℕ} (hm : 0 < m)
    (hper : Function.Periodic F m) (hsupport : ∀ p : ℕ, p.Prime → Z < p → m.Coprime p) :
    Tendsto (weightedMean F (tailWindow Z T)) atTop
      (𝓝 (periodMean F m * ∑ p ∈ primesBetween Z T, ((1 : ℝ)/p) * (1/p))) := by
  have hi (p : ℕ) (hp : p ∈ primesBetween Z T) :
      Tendsto (fun N => ((1 : ℝ)/p) * freq (fun n => F n ∧ p ∣ n) N) atTop
        (𝓝 (((1 : ℝ)/p) * (periodMean F m * (1/p)))) := by
    have pp := (mem_filter.mp hp).2
    apply tendsto_const_nhds.mul
    simpa only [periodMean_dvd p pp.pos] using
      A071324.CRT.tendsto_freq_inter hm pp.pos hper (dvd_periodic p)
        (hsupport p pp (mem_Ioc.mp (mem_filter.mp hp).1).1)
  have ht : Tendsto (fun N => ∑ p ∈ primesBetween Z T,
      ((1 : ℝ)/p) * freq (fun n => F n ∧ p ∣ n) N) atTop
      (𝓝 (∑ p ∈ primesBetween Z T, ((1 : ℝ)/p) * (periodMean F m * (1/p)))) :=
    tendsto_finsetSum _ hi
  have he : (∑ p ∈ primesBetween Z T, ((1 : ℝ)/p) * (periodMean F m * (1/p))) =
      periodMean F m * ∑ p ∈ primesBetween Z T, ((1 : ℝ)/p) * (1/p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [he] at ht
  exact ht.congr' (.of_forall (fun N => (weightedMean_window F Z T N).symm))

/-- The upper limit of the conditional weighted sum is at most d(F)/Z. The
quantified epsilon form works even when the actual mean is not yet known to converge. -/
theorem eventually_weightedMean_primeTail_le {F : ℕ → Prop} {m Z : ℕ} (hm : 0 < m)
    (hZ : 0 < Z) (hper : Function.Periodic F m)
    (hsupport : ∀ p : ℕ, p.Prime → Z < p → m.Coprime p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, weightedMean F (primeTail Z) N ≤ periodMean F m / (Z : ℝ) + ε := by
  obtain ⟨T₀,hT₀⟩ := exists_nat_gt (2/ε)
  let T := max Z T₀
  have hZT : Z ≤ T := le_max_left _ _
  have hTr : 0 < (T : ℝ) := by exact_mod_cast lt_of_lt_of_le hZ hZT
  have hTbig : 2/ε < (T : ℝ) := hT₀.trans_le (by exact_mod_cast (le_max_right Z T₀))
  have hsmall : 1/(T : ℝ) < ε/2 := by
    apply (div_lt_iff₀ hTr).mpr
    have h := (div_lt_iff₀ hε).mp hTbig
    nlinarith
  let L := periodMean F m * ∑ p ∈ primesBetween Z T, ((1 : ℝ)/p)*(1/p)
  have hlim : Tendsto (weightedMean F (tailWindow Z T)) atTop (𝓝 L) :=
    tendsto_weightedMean_window hm hper hsupport
  have hL : L ≤ periodMean F m / (Z : ℝ) := by
    have hd : 0 ≤ periodMean F m := by unfold periodMean; positivity
    simpa only [L, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left (prime_reciprocal_squares_le Z T hZ) hd
  have hevent := Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)
  filter_upwards [hevent, eventually_ge_atTop T] with N hnear hTN
  have hN : 0 < N := lt_of_lt_of_le hZ (hZT.trans hTN)
  rw [Real.dist_eq] at hnear
  have hnear' := (abs_lt.mp hnear).2
  have hrem := weightedMean_window_le F T N N (lt_of_lt_of_le hZ hZT) hN
  have hfun : tailWindow Z N = fun n => tailWindow Z T n + tailWindow T N n :=
    funext (tailWindow_split hZT hTN)
  rw [weightedMean_primeTail_eq_window, hfun, weightedMean_add]
  linarith

end A382837Density

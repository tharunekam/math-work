module

public import ExactClass
import all NumericHeight
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

public section

open scoped goldenRatio

namespace A154258.PeriodCount

/-- Binet's Fibonacci–golden-ratio identity gives a one-exponent gap. -/
theorem fib_between_powers (n : ℕ) : φ^n ≤ (Nat.fib (n+2) : ℝ) ∧
    (Nat.fib (n+2) : ℝ) ≤ φ^(n+1) := by
  have hrec : (Nat.fib (n+2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n+1) : ℝ) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  have he := Real.goldenRatio_mul_fib_succ_add_fib n
  have ha := mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) (Nat.cast_nonneg (α := ℝ) (Nat.fib n))
  have hb := mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) (Nat.cast_nonneg (α := ℝ) (Nat.fib (n+1)))
  constructor
  · by_contra! h
    have hl := mul_lt_mul_of_pos_left h Real.goldenRatio_pos
    rw [hrec] at hl
    rw [pow_succ] at he
    nlinarith only [hl,he,ha]
  · rw [hrec]
    nlinarith only [he,hb]

private theorem index_log_window {d k X : ℕ} (hd : 0 < d)
    (hl : height d k ≤ X) (hu : X < height d (k+1)) :
    (k : ℝ) ≤ Real.log X / (2*(d:ℝ)*Real.log φ) ∧
      Real.log X / (2*(d:ℝ)*Real.log φ) ≤ k+3 := by
  have hphi := Real.log_pos Real.one_lt_goldenRatio
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < 2*(d:ℝ)*Real.log φ := by positivity
  have h₁ := (fib_between_powers (2*(d*k)+2)).1
  rw [show 2*(d*k)+2+2=2*(d*k)+4 by omega] at h₁
  have h₂ := (fib_between_powers (2*(d*(k+1))+2)).2
  rw [show 2*(d*(k+1))+2+2=2*(d*(k+1))+4 by omega,
    show 2*(d*(k+1))+2+1=2*(d*(k+1))+3 by omega] at h₂
  have hl' : φ^(2*(d*k)+2) ≤ (X:ℝ) := h₁.trans (by exact_mod_cast hl)
  have hu' : (X:ℝ) ≤ φ^(2*(d*(k+1))+3) := (show (X:ℝ) ≤ (height d (k+1):ℝ) by exact_mod_cast hu.le).trans h₂
  have hp := pow_pos Real.goldenRatio_pos (2*(d*k)+2)
  have hlr := Real.log_le_log hp hl'
  have hur := Real.log_le_log (hp.trans_le hl') hu'
  rw [Real.log_pow] at hlr hur
  push_cast at hlr hur
  constructor
  · apply (le_div_iff₀ hq).mpr
    nlinarith only [hlr,hphi]
  · apply (div_le_iff₀ hq).mpr
    have hprod := mul_nonneg (sub_nonneg.mpr hd1) hphi.le
    nlinarith only [hur,hprod,hphi]

private theorem transfer_error {A D c k z : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hkz : k ≤ z) (hzk : z ≤ k+3)
    (hl : 2*D*k^2 ≤ A+c*k) (hu : A ≤ 2*D*k^2+D*(20*k+50)) :
    |A-2*D*z^2| ≤ (50*D+c)*(1+z) := by
  have hz := hk.trans hkz
  have hs : k^2 ≤ z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hkz) (add_nonneg hk hz)]
  have ht : z^2 ≤ (k+3)^2 := by
    have hh : 0 ≤ k+3+z := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzk) hh]
  have hDk := mul_nonneg hD hk
  have hDz := mul_nonneg hD (sub_nonneg.mpr hkz)
  have hcz := mul_nonneg hc (sub_nonneg.mpr hkz)
  have hcZ := mul_nonneg hc hz
  apply abs_le.mpr
  constructor
  · nlinarith only [hl,mul_le_mul_of_nonneg_left ht hD,hDk,hDz,hcz,hD,hc]
  · nlinarith only [hu,mul_le_mul_of_nonneg_left hs hD,hDk,hDz,hcZ,hc]

/-- The sharp logarithmic-square coefficient for the actual represented count
in any unsupported residue class, with an error bounded at every sufficiently
large X by a fixed constant times 1+log X. An empty table gives zero count. -/
theorem unsupported_log_main_term {M r d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hperiod : ∀ i k : ℕ, Nat.fib (i+d*k) ≡ Nat.fib i [MOD 2*M])
    (hu : Criterion.Unsupported M r) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ X ≥ height d (M+5),
      |((representedThrough M r X).card : ℝ) -
        ((residueTable M r d).card:ℝ) * (Real.log X)^2 / (2*(d:ℝ)^2*(Real.log φ)^2)| ≤
          E*(1+Real.log X) := by
  let D : ℝ := (residueTable M r d).card
  let c : ℝ := ((M:ℝ)+1)*d*(32*M+64)
  let q : ℝ := 2*(d:ℝ)*Real.log φ
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have hphi := Real.log_pos Real.one_lt_goldenRatio
  have hq : 0 < q := by dsimp [q]; positivity
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ 50*D+c := by positivity
  refine ⟨(50*D+c)*(1+q⁻¹),by positivity,?_⟩
  intro X hX
  obtain ⟨k,hl,hh,hlo,hhi⟩ := unsupported_height_count hM hd hperiod hu X hX
  obtain ⟨hkz,hzk⟩ := index_log_window hd hl hh
  let z : ℝ := Real.log X / q
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hlow : (2:ℝ)*D*(k:ℝ)^2 ≤ ((representedThrough M r X).card:ℝ)+c*k := by
    dsimp [D,c]
    push_cast
    have ht : (2:ℝ)*(residueTable M r d).card*(k:ℝ)^2 ≤
        ((representedThrough M r X).card:ℝ)+((M:ℝ)+1)*(d*k)*(32*M+64) := by exact_mod_cast hlo
    nlinarith only [ht]
  have hhigh : ((representedThrough M r X).card:ℝ) ≤ (2:ℝ)*D*(k:ℝ)^2+D*(20*k+50) := by
    dsimp [D]
    exact_mod_cast hhi
  have he := transfer_error (z := z) hD hc hk hkz hzk hlow hhigh
  have hx : 0 ≤ Real.log X := by
    have hzero : 0 ≤ Real.log X / q := hk.trans hkz
    simpa only [zero_mul] using (le_div_iff₀ hq).mp hzero
  have hscale : 1+z ≤ (1+q⁻¹)*(1+Real.log X) := by
    dsimp [z]
    rw [div_eq_mul_inv]
    nlinarith only [hx,inv_nonneg.mpr hq.le]
  have hcoeff : 2*D*z^2 = ((residueTable M r d).card:ℝ)*(Real.log X)^2 /
      (2*(d:ℝ)^2*(Real.log φ)^2) := by
    dsimp [D,z,q]
    field_simp [hdpos.ne',hphi.ne'] <;> ring
  rw [← hcoeff]
  calc
    _ ≤ _ := he
    _ ≤ (50*D+c)*((1+q⁻¹)*(1+Real.log X)) := mul_le_mul_of_nonneg_left hscale hC
    _ = _ := by ring

end A154258.PeriodCount

#print axioms A154258.PeriodCount.fib_between_powers
#print axioms A154258.PeriodCount.unsupported_log_main_term

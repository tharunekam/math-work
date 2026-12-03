import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace A187142CF

noncomputable def completeQuotient (k m d : ℕ) : ℝ := (Real.sqrt k + m) / d

theorem floor_complete {k a m d q : ℕ} (ha₁ : a*a ≤ k)
    (ha₂ : k < (a+1)*(a+1)) (hd : 0 < d)
    (hlo : q*d ≤ a+m) (hhi : a+m < (q+1)*d) :
    ⌊completeQuotient k m d⌋ = (q : ℤ) := by
  have hs₁ : (a : ℝ) ≤ Real.sqrt k := (Real.le_sqrt (by positivity) (by positivity)).mpr (by
    rw [pow_two]; exact_mod_cast ha₁)
  have hs₂ : Real.sqrt k < (a : ℝ)+1 := (Real.sqrt_lt (by positivity) (by positivity)).mpr (by
    rw [pow_two]; exact_mod_cast ha₂)
  have hl : (q:ℝ)*d ≤ (a:ℝ)+m := by exact_mod_cast hlo
  have hu : (a:ℝ)+m+1 ≤ ((q:ℝ)+1)*d := by exact_mod_cast Nat.succ_le_of_lt hhi
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [Int.floor_eq_iff, completeQuotient, Int.cast_natCast]
  constructor
  · apply (le_div_iff₀ hd').2
    linarith
  · apply (div_lt_iff₀ hd').2
    linarith

theorem floor_complete_div {k m d : ℕ} (hd : 0 < d) :
    ⌊completeQuotient k m d⌋ = ((k.sqrt + m) / d : ℕ) := by
  apply floor_complete (Nat.sqrt_le k) (Nat.lt_succ_sqrt k) hd (Nat.div_mul_le_self _ _)
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ _ hd

theorem next_complete {k m d q m' d' : ℕ}
    (hf : ⌊completeQuotient k m d⌋ = (q : ℤ))
    (hd : 0 < d) (hd' : 0 < d') (hm : q*d = m+m')
    (hk : k = m'*m' + d*d') :
    Int.fract (completeQuotient k m d) ≠ 0 ∧
      (Int.fract (completeQuotient k m d))⁻¹ = completeQuotient k m' d' := by
  have hD : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hD' : (d':ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
  have hM : (q:ℝ)*d = (m:ℝ)+m' := by exact_mod_cast hm
  have hK : (k:ℝ) = (m':ℝ)*m' + (d:ℝ)*d' := by exact_mod_cast hk
  have hfrac : Int.fract (completeQuotient k m d) = (Real.sqrt k - m')/d := by
    rw [Int.fract, hf, Int.cast_natCast, completeQuotient]
    field_simp [hD]
    linarith
  have hprod : Int.fract (completeQuotient k m d) * completeQuotient k m' d' = 1 := by
    rw [hfrac, completeQuotient, div_mul_div_comm, div_eq_iff (mul_ne_zero hD hD')]
    nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)]
  constructor
  · intro hz
    simp [hz] at hprod
  · exact inv_eq_of_mul_eq_one_right hprod

theorem stream_transition {v : ℝ} {n k m d m' d' : ℕ}
    (h : GenContFract.IntFractPair.stream v n =
      some (GenContFract.IntFractPair.of (completeQuotient k m d)))
    (hd : 0 < d) (hd' : 0 < d') (hm : ((k.sqrt + m) / d)*d = m+m')
    (hk : k = m'*m' + d*d') :
    GenContFract.IntFractPair.stream v (n+1) =
      some (GenContFract.IntFractPair.of (completeQuotient k m' d')) := by
  obtain ⟨hn, hi⟩ := next_complete (floor_complete_div hd) hd hd' hm hk
  rw [GenContFract.IntFractPair.stream_succ_of_some h hn]
  change some (GenContFract.IntFractPair.of (Int.fract (completeQuotient k m d))⁻¹) = _
  rw [hi]

end A187142CF

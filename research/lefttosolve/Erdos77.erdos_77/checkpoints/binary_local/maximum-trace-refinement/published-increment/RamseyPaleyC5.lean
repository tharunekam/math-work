import PaleyUpstreamOddCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Finite-power form of the registered odd-cycle bound, specialized to the pentagon.
PaleyUpstreamOddCycle stages the original upstream proof of
itp-shannon-capacity-c7.R1.H1 without source edits. The proof and reduction
credit @mbilenko03. The five-cycle Shannon capacity result is due to Lovász.
-/

open SimpleGraph OMA.S_itp_shannon_capacity_c7

namespace Erdos77PaleyLovasz

theorem theta_five : lovaszThetaOddCycle 5 = Real.sqrt 5 := by
  change 5 * Real.cos (Real.pi / 5) / (1 + Real.cos (Real.pi / 5)) = Real.sqrt 5
  rw [Real.cos_pi_div_five]
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  apply (div_eq_iff (by positivity)).mpr
  nlinarith

private theorem indep_card_le (m : ℕ) :
    (strongPow (cycleGraph 5) m).indepNum ≤ 5 ^ m := by
  classical
  obtain ⟨S,h⟩ := (strongPow (cycleGraph 5) m).maximumIndepSet_exists
  rw [← maximumIndepSet_card_eq_indepNum S h]
  simpa using Finset.card_le_univ S

private theorem root_bdd : BddAbove (Set.range (fun k : ℕ =>
    ((strongPow (cycleGraph 5) (k+1)).indepNum : ℝ) ^ ((1:ℝ)/((k:ℝ)+1)))) := by
  refine ⟨5, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h : ((strongPow (cycleGraph 5) (k+1)).indepNum : ℝ) ≤ (5:ℝ)^(k+1) := by
    exact_mod_cast indep_card_le (k+1)
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) h
    (show 0 ≤ (1:ℝ)/((k:ℝ)+1) by positivity)
  calc
    _ ≤ ((5:ℝ)^(k+1))^((1:ℝ)/((k:ℝ)+1)) := hp
    _ = 5 := by
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using
        Real.pow_rpow_inv_natCast (by norm_num : 0 ≤ (5:ℝ)) (Nat.succ_ne_zero k)

theorem indepSet_card {m : ℕ} (S : Finset (Fin m → Fin 5))
    (hS : (strongPow (cycleGraph 5) m).IsIndepSet (S : Set (Fin m → Fin 5))) :
    (S.card : ℝ) ≤ (Real.sqrt 5)^m := by
  classical
  cases m with
  | zero =>
    have h := Finset.card_le_univ S
    have h' : S.card ≤ 1 := by simpa using h
    simpa using (show (S.card : ℝ) ≤ 1 by exact_mod_cast h')
  | succ k =>
    have hroot := le_ciSup root_bdd k
    have hcap : shannonCapacity (cycleGraph 5) ≤ lovaszThetaOddCycle 5 :=
      OMA.solution 2 (by decide)
    have hr : ((strongPow (cycleGraph 5) (k+1)).indepNum : ℝ) ^
        ((1:ℝ)/((k:ℝ)+1)) ≤ Real.sqrt 5 :=
      hroot.trans (hcap.trans_eq theta_five)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr (k+1)
    have hcancel : (((strongPow (cycleGraph 5) (k+1)).indepNum : ℝ) ^
        ((1:ℝ)/((k:ℝ)+1)))^(k+1) = (strongPow (cycleGraph 5) (k+1)).indepNum := by
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using
        Real.rpow_inv_natCast_pow (Nat.cast_nonneg ((strongPow (cycleGraph 5) (k+1)).indepNum))
          (Nat.succ_ne_zero k)
    rw [hcancel] at hpow
    exact (show (S.card:ℝ) ≤ (strongPow (cycleGraph 5) (k+1)).indepNum by
      exact_mod_cast hS.card_le_indepNum).trans hpow

end Erdos77PaleyLovasz

#print axioms Erdos77PaleyLovasz.theta_five
#print axioms Erdos77PaleyLovasz.indepSet_card

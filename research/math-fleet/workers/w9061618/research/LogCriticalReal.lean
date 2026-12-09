import LogCriticalEffective
import Mathlib.Analysis.Asymptotics.Defs

open Filter Asymptotics

namespace DenseSidon.MixedRadix.LogCritical

open Critical (rate rate_bounds)

private theorem rational_window {ε : ℝ} (pos : 0<ε) :
    ∃ a b : ℕ, 0<b ∧ (a:ℝ)<rate*b ∧ (rate-ε)*b≤a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  let b := n+1
  have bp : 0<b := Nat.succ_pos _
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have spread : 2<(b:ℝ)*ε := by
    have s := (div_lt_iff₀ pos).mp hn
    have nb : (n:ℝ) ≤ b := by exact_mod_cast (Nat.le_succ n)
    exact s.trans_le (mul_le_mul_of_nonneg_right nb pos.le)
  let k : ℕ := ⌊rate*(b:ℝ)⌋₊
  let a : ℕ := k-1
  have rc : 0<rate := by linarith [rate_bounds.1]
  have floor_lo : (k:ℝ) ≤ rate*b := Nat.floor_le (mul_nonneg rc.le br.le)
  have floor_hi : rate*b < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have fit : k ≤ a+1 := by dsimp [a]; omega
  have fitR : (k:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast fit
  refine ⟨a,b,bp,?_,?_⟩
  · by_cases zero : k=0
    · have az : a=0 := by dsimp [a]; omega
      rw [az,Nat.cast_zero]
      exact mul_pos rc br
    · have ordered : a<k := by dsimp [a]; omega
      have orderedR : (a:ℝ)<k := by exact_mod_cast ordered
      exact orderedR.trans_le floor_lo
  · nlinarith only [spread,floor_hi,fitR]

/-- The fixed Sidon set has the real-exponent lower counting bound with unit
multiplicative constant, eventually for each exponent below √2−1. -/
theorem real_lower {β : ℝ} (hβ : β<rate) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      (N:ℝ)^β ≤ ((Set.Icc 1 N ∩ sidonSet).ncard:ℝ) := by
  obtain ⟨a,b,bp,sub,above⟩ := rational_window (sub_pos.mpr hβ)
  have br : (0:ℝ)<b := by exact_mod_cast bp
  obtain ⟨N₀,lower⟩ := all_rational_exponents a b sub
  refine ⟨max N₀ 1,?_⟩
  intro N bound
  have n0 := (le_max_left _ _).trans bound
  have nr : (1:ℝ) ≤ N := by exact_mod_cast ((le_max_right N₀ 1).trans bound)
  have exponent : β ≤ (a:ℝ)/b := (le_div_iff₀ br).mpr (by nlinarith only [above])
  apply (Real.rpow_le_rpow_of_exponent_le nr exponent).trans
  by_contra! bad
  have count : (0:ℝ) ≤ ((Set.Icc 1 N ∩ sidonSet).ncard:ℝ) := Nat.cast_nonneg _
  have raised := pow_lt_pow_left₀ bad count bp.ne'
  have eq : ((N:ℝ)^((a:ℝ)/b))^b = (N:ℝ)^a := by
    calc
      ((N:ℝ)^((a:ℝ)/b))^b = ((N:ℝ)^((a:ℝ)/b))^(b:ℝ) := (Real.rpow_natCast _ _).symm
      _ = (N:ℝ)^(((a:ℝ)/b)*b) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (N:ℝ)^(a:ℝ) := by rw [div_mul_cancel₀ _ br.ne']
      _ = (N:ℝ)^a := Real.rpow_natCast _ _
  rw [eq] at raised
  have h : (N:ℝ)^a ≤ ((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)^b := by exact_mod_cast lower N n0
  exact (not_lt_of_ge h) raised

theorem real_critical_sidon_density : ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∀ ε : ℝ, 0<ε →
      (fun n : ℕ => (n:ℝ)^(Real.sqrt 2-1-ε)) =O[atTop]
        (fun n : ℕ => ((Set.Icc 1 n ∩ A).ncard:ℝ)) := by
  refine ⟨sidonSet,sidonSet_infinite,sidonSet_sidon,?_⟩
  intro ε he
  obtain ⟨N₀,hN⟩ := real_lower (β:=rate-ε) (by linarith)
  apply Asymptotics.IsBigO.of_bound (1:ℝ)
  rw [eventually_atTop]
  refine ⟨N₀,?_⟩
  intro n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _),one_mul]
  exact hN n hn

end DenseSidon.MixedRadix.LogCritical

#print axioms DenseSidon.MixedRadix.LogCritical.real_lower
#print axioms DenseSidon.MixedRadix.LogCritical.real_critical_sidon_density

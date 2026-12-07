import LowPartition
import PrimeBands

namespace Fleet687.Rosser.HornerBound

open Finset Nat Fleet687.Bonferroni

private theorem rational_log_two : Real.log 2 ≤ 7/10 := by
  have power : (2:ℝ)≤(647/640:ℝ)^64 := by norm_num
  have monotone := Real.log_le_log (by norm_num : (0:ℝ)<2) power
  rw [Real.log_pow] at monotone
  have bound := Real.log_le_sub_one_of_pos (by norm_num : 0<(647/640:ℝ))
  push_cast at monotone
  linarith

theorem low_shell_mass (x c m j : ℕ) (large : 1024≤c) (early : j<m) :
    ∑ p∈block x c m j,primeWeight p ≤ 4/5 := by
  let A := (384*c)*2^(m-(j+1))
  let E := (2:ℕ)^(2*A)
  have pos : 0<2^(m-(j+1)) := by positivity
  have largeA : 2500≤A := by
    have h := Nat.mul_le_mul_left (384*c) pos
    dsimp [A]
    rw [Nat.mul_one] at h
    omega
  have low : edge c m (j+1)=2^A := rfl
  have high : edge c m j=E := by
    dsimp [edge,E,A]
    rw [show m-j=m-(j+1)+1 by omega,pow_succ]
    congr 1
    ring
  have powers : 2^A≤E := Nat.pow_le_pow_right (by decide : 0<2) (by omega : A≤2*A)
  have estimate := fifth_shell_from_ratio (by omega : 128≤A) powers
  have ap : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ratio : Real.log (E:ℝ)/Real.log ((2:ℝ)^A) = 2 := by
    dsimp only [E]
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    field_simp [ap.ne',lp.ne'] <;> ring
  rw [ratio] at estimate
  push_cast at estimate
  have small : (2:ℝ)/A ≤ 1/1000 := (div_le_iff₀ ap).mpr (by
    have n : (2500:ℝ)≤A := by exact_mod_cast largeA
    linarith)
  have bound : (11112:ℝ)/10000*Real.log 2+2/A≤4/5 := by linarith [rational_log_two]
  have subset : block x c m j ⊆ (Ioc (2^A) E).filter Nat.Prime := by
    intro p member
    rw [block,bandPrimes,if_pos early] at member
    obtain ⟨inside,between⟩ := mem_filter.mp member
    rw [low,high] at between
    exact mem_filter.mpr ⟨mem_Ioc.mpr between,(mem_primesLE.mp inside).2⟩
  calc
    _ = ∑ p∈block x c m j,(p:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro p hp
      exact if_pos (mem_filter.mp (subset hp)).2
    _ ≤ ∑ p∈(Ioc (2^A) E).filter Nat.Prime,(p:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)
    _ ≤ 4/5 := estimate.trans bound

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.low_shell_mass

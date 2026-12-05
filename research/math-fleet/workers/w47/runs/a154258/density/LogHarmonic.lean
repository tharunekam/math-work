module

public import Positive
import all Positive
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith

public section

open Filter ArithmeticFunction
namespace A154258

/-- The weight of a represented integer is counted once, regardless of its witnesses. -/
noncomputable def logMass (S : Set ℕ) (n : ℕ) : ℝ :=
  S.indicator (fun k : ℕ => Real.log k / k) n

private theorem logMass_nonneg (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ logMass S n := by
  classical
  by_cases h : n ∈ S
  · rw [logMass, Set.indicator_of_mem h]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg n)
  · simp [logMass, h]

/-- A set containing all sufficiently large translates of primes in one reduced class
has divergent logarithmically weighted harmonic series. -/
theorem not_summable_logMass_of_shift {M a c B : ℕ} (hM : 0 < M)
    (ha : a.Coprime M) {S : Set ℕ}
    (hs : ∀ p : ℕ, B ≤ p → p.Prime → p ≡ a [MOD M] → p + c ∈ S) :
    ¬ Summable (logMass S) := by
  classical
  let _ : NeZero M := ⟨hM.ne'⟩
  intro h
  have hshift : Summable (fun p : ℕ => logMass S (p + c)) :=
    h.comp_injective (fun _ _ he => Nat.add_right_cancel he)
  have hmult : Summable (fun p : ℕ => 2 * logMass S (p+c)) := hshift.mul_left 2
  apply vonMangoldt.not_summable_residueClass_prime_div ((ZMod.isUnit_iff_coprime a M).2 ha)
  apply Summable.of_norm_bounded_eventually_nat hmult
  filter_upwards [eventually_ge_atTop (max B (max c 3))] with p hbound
  have hpB : B ≤ p := le_trans (le_max_left ..) hbound
  have hpc : c ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  have hzero : 0 ≤ 2 * logMass S (p+c) := mul_nonneg (by norm_num) (logMass_nonneg _ (by omega))
  by_cases hp : p.Prime
  · by_cases he : (p : ZMod M) = a
    · have hmem := hs p hpB hp ((ZMod.natCast_eq_natCast_iff ..).1 he)
      have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hsumpos : 0 < (p : ℝ) + c := by positivity
      have hcr : (c : ℝ) ≤ p := by exact_mod_cast hpc
      have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
      have hl' : Real.log p ≤ Real.log ((p : ℝ)+c) := Real.log_le_log hpos (le_add_of_nonneg_right (Nat.cast_nonneg c))
      simp only [if_pos hp, vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq,
        he, if_true, vonMangoldt_apply_prime hp, logMass, hmem, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hl hpos.le), Nat.cast_add]
      rw [← mul_div_assoc, div_le_div_iff₀ hpos hsumpos]
      nlinarith only [mul_nonneg hl (sub_nonneg.mpr hcr),
        mul_nonneg (sub_nonneg.mpr hl') hpos.le]
    · simpa [hp, vonMangoldt.residueClass, Set.indicator, he] using hzero
  · simpa [hp] using hzero

/-- Every residue class with an admissible coprime Fibonacci shift supports a
divergent logarithmically weighted harmonic series of distinct represented integers. -/
theorem not_summable_logMass_of_coprime_shift {M r a s t : ℕ} (hM : 0 < M)
    (ha : a.Coprime M) (hs : 1 < s) (ht : 1 < t)
    (ho : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hr : a + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M]) :
    ¬ Summable (logMass {n : ℕ | n ≡ r [MOD M] ∧ Rep n}) := by
  apply not_summable_logMass_of_shift (c := Nat.fib s + Nat.fib t ^ 2) (B := 3) hM ha
  intro p hp3 hp hpa
  constructor
  · simpa only [← Nat.add_assoc] using ((hpa.add_right _).add_right _).trans hr
  · exact ⟨p,s,t,hp,hp.odd_of_ne_two (by omega),hs,ht,ho,Nat.add_assoc ..⟩

end A154258

#print axioms A154258.not_summable_logMass_of_shift
#print axioms A154258.not_summable_logMass_of_coprime_shift

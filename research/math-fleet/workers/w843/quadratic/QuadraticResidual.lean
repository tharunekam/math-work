import FormalConjectures.ErdosProblems.«687»
import Mathlib

/-! The registered quadratic residual and the eventual quadratic bound on Y.
The definition of H1 and the elementary CRT and zero-witness lemmas are
taken from the canonical R5.H2.R1 file, credited there to @Oceanswave.
The equivalence uses the actual maximum over covering lengths. -/

namespace Fleet687.Quadratic

open Filter Asymptotics

private lemma eq_zero_of_all_mod_ne_one {x y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p)
    (hne : ∀ p ≤ x, p.Prime → a p % p ≠ 1) : y = 0 := by
  by_contra hy0
  obtain ⟨p, hpx, hp, hp1⟩ := ha 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [Nat.mod_eq_of_lt hp.one_lt] at hp1
  exact hne p hpx hp hp1.symm

private lemma eq_zero_of_homogeneous_zero {x y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p)
    (h0 : ∀ p ≤ x, p.Prime → a p % p = 0) : y = 0 :=
  eq_zero_of_all_mod_ne_one ha fun p hpx hp h1 => by
    rw [h0 p hpx hp] at h1
    omega

private lemma exists_prime_mod_ne_zero {x y : ℕ} {a : ℕ → ℕ} (hy : 1 ≤ y)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) :
    ∃ p ≤ x, p.Prime ∧ a p % p ≠ 0 := by
  by_contra hall
  have hy0 : y = 0 := eq_zero_of_homogeneous_zero ha fun p hpx hp => by
    by_contra hnz
    exact hall ⟨p, hpx, hp, hnz⟩
  omega

private lemma lt_prod_of_covered_by_finset {x y : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}
    (hS : S ⊆ (Finset.range (x + 1)).filter Nat.Prime)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p) :
    y < ∏ p ∈ S, p := by
  by_contra hy
  have hle : ∏ p ∈ S, p ≤ y := by omega
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hS hp)).2
  have hprod_pos : 1 ≤ ∏ p ∈ S, p :=
    Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero)
  have hs : ∀ p ∈ S, (fun q : ℕ => q) p ≠ 0 := fun p hp => (hprime p hp).ne_zero
  have pp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun p hp q hq hpq => (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  let k := Nat.chineseRemainderOfFinset (fun p => a p + 1) (fun q => q) S hs pp
  have hk : (k : ℕ) < ∏ p ∈ S, p := Nat.chineseRemainderOfFinset_lt_prod _ _ hs pp
  obtain ⟨m₀, hm1, hmP, hmk⟩ :
      ∃ m₀, 1 ≤ m₀ ∧ m₀ ≤ ∏ p ∈ S, p ∧ ∀ p ∈ S, m₀ ≡ (k : ℕ) [MOD p] := by
    by_cases h0 : (k : ℕ) = 0
    · refine ⟨∏ p ∈ S, p, hprod_pos, le_rfl, fun p hp => ?_⟩
      rw [h0]
      exact Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_prod_of_mem (fun q => q) hp)
    · exact ⟨(k : ℕ), Nat.pos_of_ne_zero h0, hk.le, fun _ _ => Nat.ModEq.refl _⟩
  obtain ⟨p, hpS, hpm⟩ := ha m₀ (Finset.mem_Icc.mpr ⟨hm1, hmP.trans hle⟩)
  have hmod : a p ≡ a p + 1 [MOD p] :=
    Nat.ModEq.trans hpm.symm (Nat.ModEq.trans (hmk p hpS) (k.2 p hpS))
  have hdvd : p ∣ a p + 1 - a p := (Nat.modEq_iff_dvd' (Nat.le_add_right (a p) 1)).mp hmod
  have hsub : a p + 1 - a p = 1 := by omega
  rw [hsub] at hdvd
  exact (hprime p hpS).not_dvd_one hdvd

def H1 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, 5 ≤ x → X ≤ x → ∀ y : ℕ, x < y →
    (∃ a : ℕ → ℕ,
      (∃ p ≤ x, p.Prime ∧ a p % p ≠ 0) ∧
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) ∧
      ¬ ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
        ∏ p ∈ S, p ≤ x ^ 2 ∧
        ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p) →
    y ≤ x ^ 2

/-- The supremum defining the canonical covering length is attained. -/
theorem attained (x : ℕ) : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
  let A := {y : ℕ | Green46.IsCoveredByResidues x y}
  change sSup A ∈ A
  apply Nat.sSup_mem
  · exact ⟨0, fun _ => 0, by simp⟩
  · exact ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩

private theorem at_most_Y {x y : ℕ} (h : Green46.IsCoveredByResidues x y) :
    y ≤ Erdos687.Y x := by
  change y ≤ sSup {k : ℕ | Green46.IsCoveredByResidues x k}
  exact le_csSup (s := {k : ℕ | Green46.IsCoveredByResidues x k})
    ⟨primorial x, fun _ hy => (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩ h

theorem residual_iff_eventual : H1 ↔ ∀ᶠ x : ℕ in atTop, Erdos687.Y x ≤ x ^ 2 := by
  constructor
  · rintro ⟨N, hN⟩
    apply eventually_atTop.mpr
    refine ⟨max N 5, ?_⟩
    intro x hx
    have hn := (le_max_left N 5).trans hx
    have h5 := (le_max_right N 5).trans hx
    obtain ⟨a, ha⟩ := attained x
    by_cases hsmall : Erdos687.Y x ≤ x
    · exact hsmall.trans (by nlinarith)
    have hxy : x < Erdos687.Y x := by omega
    by_cases support : ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
        ∏ p ∈ S, p ≤ x ^ 2 ∧
        ∀ m ∈ Finset.Icc 1 (Erdos687.Y x), ∃ p ∈ S, m % p = a p % p
    · obtain ⟨S, sub, small, cover⟩ := support
      exact (lt_prod_of_covered_by_finset sub cover).le.trans small
    · exact hN x h5 hn _ hxy ⟨a, exists_prime_mod_ne_zero (by omega) ha, ha, support⟩
  · intro h
    obtain ⟨N, hn⟩ := eventually_atTop.mp h
    refine ⟨N, ?_⟩
    rintro x _ hx y _ ⟨a, _, covered, _⟩
    exact (at_most_Y ⟨a, covered⟩).trans (hn x hx)

/-- This uses the little-o statement as a hypothesis. The public
FormalConjectures declaration is deliberately absent from the proof term. -/
theorem residual_of_little_o
    (h : (fun x : ℕ => (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ => (x : ℝ) ^ 2)) : H1 := by
  apply residual_iff_eventual.mpr
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1)] with x hx
  have bound : (Erdos687.Y x : ℝ) ≤ (x : ℝ) ^ 2 := by
    have nonnegY : (0 : ℝ) ≤ (Erdos687.Y x : ℝ) := Nat.cast_nonneg _
    have nonnegSquare : (0 : ℝ) ≤ (x : ℝ) ^ 2 := sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg nonnegY,
      abs_of_nonneg nonnegSquare, one_mul] using hx
  exact_mod_cast bound

#print axioms residual_iff_eventual
#print axioms residual_of_little_o

end Fleet687.Quadratic

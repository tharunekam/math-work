import W69SiftedDensity
import W69SieveModuli
import W69Polylog

/-! # Erdős 1191(i) for Sidon sets of primes -/

namespace Erdos1191Research

open Filter Topology

/-- Primes larger than the modulus occupy only its reduced residue classes. -/
theorem sparse_residues_of_eventually_prime (A : Set ℕ)
    (hprime : ∃ T : ℕ, ∀ x ∈ A, T ≤ x → x.Prime) :
    ∀ C : ℕ, ∃ m > 0, ∃ R : Finset ℕ, C * R.card < m ∧
      ∃ T : ℕ, ∀ x ∈ A, T ≤ x → x % m ∈ R := by
  obtain ⟨T,hT⟩ := hprime
  intro C
  obtain ⟨m, hm, hs⟩ := exists_small_totient_modulus C
  refine ⟨m, hm, (Finset.range m).filter (Nat.Coprime m), hs, max T (m+1), ?_⟩
  intro x hx hbig
  have hxm := (le_max_right T (m+1)).trans hbig
  have hp := hT x hx ((le_max_left T (m+1)).trans hbig)
  have hcop : x.Coprime m := hp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd hm hd
    omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm), ?_⟩
  apply Nat.Coprime.symm
  change (x % m).gcd m = 1
  rw [← Nat.gcd_rec m x]
  exact hcop.symm

/-- The registered critical lower density vanishes if every sufficiently large
member of a Sidon set is prime. This includes finite sets and finite exceptions. -/
theorem critical_liminf_of_eventually_prime_sidon (A : Set ℕ) (hs : IsSidon A)
    (hprime : ∃ T : ℕ, ∀ x ∈ A, T ≤ x → x.Prime) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop = 0 := by
  classical
  by_cases hfin : A.Finite
  · apply Tendsto.liminf_eq
    apply W69Polylog.critical_tendsto_of_log_bound A (A.ncard : ℝ) 0
    apply Eventually.of_forall
    intro n
    rw [Real.rpow_zero, mul_one]
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_left : A ∩ Set.Icc 1 n ⊆ A) hfin
  · exact critical_liminf_of_sparse_residues A hfin hs (sparse_residues_of_eventually_prime A hprime)

/-- The Erdős 1191(i) conclusion for every Sidon subset of the primes. -/
theorem critical_liminf_of_prime_sidon (A : Set ℕ) (hs : IsSidon A)
    (hprime : ∀ x ∈ A, x.Prime) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop = 0 :=
  critical_liminf_of_eventually_prime_sidon A hs ⟨0, fun x hx _ => hprime x hx⟩

end Erdos1191Research
